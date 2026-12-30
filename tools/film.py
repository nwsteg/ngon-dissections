"""Render the silent dissection loops. Requires skia-python and ffmpeg."""

import subprocess
from argparse import ArgumentParser
from math import degrees, pi, sin
from pathlib import Path

import skia
from build import FIXED
from scene import ease, load_scene

ROOT = Path(__file__).resolve().parents[1]
DURATION = 9


def path_for(loops):
    path = skia.Path()
    for loop in loops:
        path.addPoly([(p.real, p.imag) for p in loop], True)
    return path


class Film:
    def __init__(self, scene, size=1080):
        self.size = size
        self.scene = scene
        self.surface = skia.Surface(size, size)
        self.path = path_for(scene.loops)
        self.fills = {
            p.i: skia.Paint(Color=int("ff" + p.color, 16), AntiAlias=True)
            for p in scene.pieces
        }
        self.outline = skia.Paint(
            Color=0x49221537,
            AntiAlias=True,
            Style=skia.Paint.kStroke_Style,
            StrokeJoin=skia.Paint.kRound_Join,
        )
        self.sparks = []
        for x, y, a, c, d in [
            (-0.408, 0.265, 0.00, 0xFFEC9F00, 1),
            (0.358, 0.406, 0.08, 0xFF009E96, 0.8),
            (0.404, -0.29, 0.17, 0xFF3954BA, 0.95),
            (-0.36, -0.37, 0.25, 0xFFDC125A, 0.58),
        ]:
            self.sparks.append((x, y, a, skia.Paint(Color=c, AntiAlias=True), d))

    def glints(self, c, t):
        for x, y, offset, paint, s in self.sparks:
            u = (t - 5.45 - offset) / 0.61
            if not 0 < u < 1:
                continue
            r = 0.018 * s * sin(pi * u) ** 2
            c.save()
            c.translate(x, y)
            c.scale(r, r)
            c.rotate(45 * (u - 0.5))
            path = skia.Path()
            path.moveTo(0, 1.2)
            path.cubicTo(0.12, 0.20, 0.18, 0.14, 1, 0)
            path.cubicTo(0.18, -0.14, 0.12, -0.20, 0, -1.2)
            path.cubicTo(-0.12, -0.20, -0.18, -0.14, -1, 0)
            path.cubicTo(-0.18, 0.14, -0.12, 0.20, 0, 1.2)
            path.close()
            c.drawPath(path, paint)
            c.restore()

    def frame(self, t):
        c = self.surface.getCanvas()
        c.clear(skia.ColorWHITE)
        c.save()
        c.translate(self.size / 2, self.size / 2)
        c.scale(self.size, -self.size)
        scene = self.scene
        for p in scene.pieces:
            if 5.5 <= t <= 6.22 and p != scene.focus:
                continue
            pose = scene.pose(p, t)
            if abs(pose.flip) < 1e-5:
                continue
            c.save()
            c.translate(pose.center.real, pose.center.imag)
            c.rotate(degrees(pose.angle))
            c.scale(pose.scale * pose.flip, pose.scale)
            c.drawPath(self.path, self.fills[p.i])
            # Hairlines keep the smallest patches visible in the distant grid.
            if (scene.n == 5 or (scene.n % 2 and scene.n >= 9)) and 1.25 < t < 5.2:
                ink = self.fills[p.i]
                edge = skia.Paint(
                    Color=ink.getColor(),
                    AntiAlias=True,
                    Style=skia.Paint.kStroke_Style,
                    StrokeJoin=skia.Paint.kRound_Join,
                )
                edge.setAlpha(196)
                width = (
                    (0.00052 if scene.n == 5 else 0.00088)
                    * ease(t, 1.25, 1.99)
                    * (1 - ease(t, 4.07, 5.2))
                )
                edge.setStrokeWidth(width / pose.scale)
                if width > 0.00003:
                    c.drawPath(self.path, edge)
            strength = 1 - ease(t, 0.52, 0.96) + ease(t, 7.96, 8.48)
            if strength > 0:
                self.outline.setAlpha(round(74 * strength))
                self.outline.setStrokeWidth(0.00043 / pose.scale)
                c.drawPath(self.path, self.outline)
            c.restore()
        self.glints(c, t)
        c.restore()
        return self.surface.makeImageSnapshot()

    def export(self, path, fps):
        path.parent.mkdir(exist_ok=True, parents=True)
        native = self.surface.makeImageSnapshot().colorType()
        fmt = {
            skia.ColorType.kBGRA_8888_ColorType: "bgra",
            skia.ColorType.kRGBA_8888_ColorType: "rgba",
        }[native]
        cmd = [
            "ffmpeg",
            "-loglevel",
            "error",
            "-y",
            "-f",
            "rawvideo",
            "-pixel_format",
            fmt,
            "-video_size",
            f"{self.size}x{self.size}",
            "-framerate",
            str(fps),
            "-i",
            "-",
            "-an",
            "-filter_threads",
            "2",
            "-vf",
            "scale=out_color_matrix=bt709:out_range=tv,format=yuv420p",
            "-c:v",
            "libx264",
            "-preset",
            "fast",
            "-threads",
            "3",
            "-crf",
            "15",
            "-colorspace",
            "bt709",
            "-color_primaries",
            "bt709",
            "-color_trc",
            "bt709",
            "-movflags",
            "+faststart",
            str(path),
        ]
        with subprocess.Popen(cmd, stdin=subprocess.PIPE) as proc:
            prior = None
            for i in range(DURATION * fps):
                t = i / fps
                if 0.52 < t < 8.48 or prior is None:
                    frame = self.frame(t)
                    pixels = frame.tobytes()
                    if i == 0:
                        prior = pixels
                else:
                    pixels = prior
                proc.stdin.write(pixels)
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError(f"Video export failed for {path}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="*", type=int)
    parser.add_argument(
        "--fixed",
        action="store_true",
        help="Make the 42-part versions for 6, 7, 12 or 14 sides",
    )
    parser.add_argument("--size", type=int, default=1080)
    parser.add_argument("--fps", type=int, default=60)
    parser.add_argument("--output", type=Path, default=ROOT / "videos")
    args = parser.parse_args()
    sides = args.n or (FIXED if args.fixed else (7,))
    if args.fixed and any(n not in (*FIXED, 7) for n in sides):
        parser.error("The fixed-count gallery contains only 6, 7, 12 and 14 sides.")
    for n in sides:
        k = 42 if args.fixed else 6 * n
        film = Film(load_scene(n, k), args.size)
        path = args.output / f"{n}-{k}.mp4"
        film.export(path, args.fps)
        print(path, flush=True)
