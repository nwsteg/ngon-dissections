"""A silent, square short about six congruent parts per side.

All paths and final placements are read from the gallery certificates.
The on-screen groups use the same rotations and flips as the loop films.
"""

import subprocess
from argparse import ArgumentParser
from cmath import exp
from math import cos, degrees, pi, sin
from pathlib import Path

import skia
from assembly import Assembly
from film import ROOT, path_for
from scene import Pose, blend, bounds, ease, load_scene
from walkthrough import FONTS, font_at

SECONDS = 18
FPS = 60
INK, RED, SOFT = 0xFF14213E, 0xFFD22050, 0xFF536581
MAIN = (540, 450, 884)
FOUR = {
    5: (292, 218, 396),
    6: (788, 218, 396),
    7: (292, 661, 396),
    8: (788, 661, 396),
}
NINE = {
    n: (540 + 305 * (i % 3 - 1), 452 + 284 * (i // 3 - 1), 285)
    for i, n in enumerate((13, 5, 6, 12, 7, 8, 11, 10, 9))
}


def mix_place(a, b, u):
    return tuple(blend(x, y, u) for x, y in zip(a, b))


def panel(n, t):
    """The heptagon stays on-screen during every camera move."""
    x, y, size = FOUR.get(n, NINE[n])
    if t < 5.65:
        if n == 7:
            return (*mix_place(MAIN, FOUR[n], ease(t, 4.53, 5.62)), 1.0)
        u = ease(t, 4.94 + 0.07 * (n == 6), 5.65)
        return x, y, size * (0.67 + 0.33 * u), u
    if t < 14.24:
        # Rotating tips sweep the circumcircle beyond the finished polygon.
        room = ease(t, 5.65, 6.12) * (1 - ease(t, 7.76, 8.15))
        return x, y, size * (1 - 0.057 * room), 1.0
    x, y, size = NINE[n]
    if t < 16.64:
        if n in FOUR:
            return (*mix_place(FOUR[n], NINE[n], ease(t, 14.24, 15.25)), 1.0)
        delay = 0.085 * (n - 9)
        u = ease(t, 14.76 + delay, 15.72 + delay)
        return x, y, size * (0.30 + 0.70 * u), ease(u, 0, 0.45)
    if n == 7:
        return (*mix_place(NINE[n], MAIN, ease(t, 16.76, 17.87)), 1.0)
    u = ease(t, 16.64, 17.38)
    return x, y, size * (1 - 0.67 * u), 1 - ease(t, 16.73, 17.32)


class Polygon:
    def __init__(self, scene):
        self.scene = scene
        self.n = scene.n
        self.origin = sum(scene.frame) / self.n
        self.parts = sorted(scene.pieces, key=lambda p: p.i)
        self.path = path_for(scene.loops)
        self.frame = path_for([scene.frame])
        self.fill = [
            skia.Paint(Color=int("ff" + p.color, 16), AntiAlias=True)
            for p in self.parts
        ]
        self.line = skia.Paint(
            AntiAlias=True,
            Color=0xFF221537,
            Style=skia.Paint.kStroke_Style,
            StrokeJoin=skia.Paint.kRound_Join,
        )
        self.hair = skia.Paint(
            AntiAlias=True,
            Style=skia.Paint.kStroke_Style,
            StrokeJoin=skia.Paint.kRound_Join,
        )
        self.rim = skia.Paint(
            AntiAlias=True,
            Color=0xFF697996,
            Style=skia.Paint.kStroke_Style,
            StrokeWidth=0.0042,
        )
        self.target = scene.target
        _, w, h = bounds(
            z * exp(1j * self.target) for loop in scene.loops for z in loop
        )
        self.grid_scale = min(0.84 / (self.n * w), 0.84 / (6 * h))
        self.turn_scale = min(
            0.89 / (max(self.n, 6) * 2 * scene.radius), self.grid_scale
        )

    def fan(self, t):
        """Each of n positions receives one copy of a group of six."""
        a = self.origin
        turn = 0.0
        poses = []
        for group in range(self.n):
            if group:
                start = 5.88 + 1.38 * (group - 1) / (self.n - 2)
                if t <= start:
                    break
                turn += 2 * pi * ease(t, start, start + 0.68) / self.n
            unit = exp(1j * turn)
            for j in range(6):
                q = self.parts[j].home
                poses.append(
                    (
                        6 * group + j,
                        Pose(
                            a + (q.center - a) * unit, q.angle + turn, q.scale, q.flip
                        ),
                    )
                )
        return reversed(poses)

    def pose(self, p, t):
        """Align each sector in one column, then stack all copies."""
        q = p.home
        col, j = divmod(p.i, 6)
        row = 2 * (j % 3) + int(q.flip < 0) if self.n % 2 else j
        grid = complex(
            0.932 * ((col + 0.5) / self.n - 0.5), 0.934 * (0.5 - (row + 0.5) / 6)
        )
        if t < 9.81:
            u = ease(t, 8.32, 9.47)
            angle = blend(
                q.angle,
                self.target,
                ease(t, 8.74 + 0.15 * p.wave, 9.55 + 0.14 * p.wave),
            )
            flip = q.flip
            if q.flip < 0:
                flip = -cos(pi * ease(t, 8.95 + 0.12 * p.wave, 9.64 + 0.08 * p.wave))
            size = blend(q.scale, self.turn_scale, ease(t, 8.32, 9.30))
            size = blend(size, self.grid_scale, ease(t, 9.37, 9.81))
            return Pose(
                blend(q.center, grid, u) + 0.05 * sin(pi * u) * q.center,
                angle,
                size,
                flip,
            )
        if t < 12.12:
            u = ease(t, 10.12, 11.47)
            z = grid * (1 - u) * exp(0.18j * sin(pi * u))
            size = blend(self.grid_scale, self.scene.spot, ease(t, 10.22, 11.43))
            return Pose(z, self.target, size, 1)
        return self.scene.pose(p, 6.22 + 2.26 * min(1, (t - 12.12) / 1.81))

    def piece(self, c, i, q, alpha=1, edge=1, heavy=0):
        if abs(q.flip) < 0.00001 or alpha <= 0:
            return
        c.save()
        c.translate(q.center.real, q.center.imag)
        c.rotate(degrees(q.angle))
        c.scale(q.scale * q.flip, q.scale)
        ink = self.fill[i]
        ink.setAlpha(round(alpha * 255))
        c.drawPath(self.path, ink)
        if heavy > 0.025 and self.n % 2:
            self.hair.setColor(ink.getColor())
            self.hair.setAlpha(round(220 * heavy * alpha))
            self.hair.setStrokeWidth(0.0031 / q.scale)
            c.drawPath(self.path, self.hair)
        if edge > 0.001:
            self.line.setAlpha(round(62 * alpha * edge))
            self.line.setStrokeWidth(0.00057 / q.scale)
            c.drawPath(self.path, self.line)
        c.restore()

    def group(self, c, t, alpha):
        if t < 8.10:
            a = ease(t, 5.18, 5.72) * (1 - ease(t, 7.76, 8.03))
            if a > 0:
                self.rim.setAlpha(round(110 * a * alpha))
                c.drawPath(self.frame, self.rim)
            for i, q in self.fan(t):
                self.piece(c, i, q, alpha)
        elif t < 14.05:
            edge = 1 - ease(t, 8.32, 8.76) + ease(t, 13.57, 13.93)
            heavy = ease(t, 8.53, 9.11) * (1 - 0.76 * ease(t, 10.39, 11.29))
            heavy *= 1 - ease(t, 12.34, 13.17)
            visible = 1 - ease(t, 11.31, 11.47) + ease(t, 12.12, 12.28)
            for p in self.scene.pieces:
                opacity = alpha if p == self.scene.focus else alpha * visible
                if opacity <= 0:
                    continue
                self.piece(c, p.i, self.pose(p, t), opacity, edge, heavy)
        else:
            for p in self.scene.pieces:
                self.piece(c, p.i, p.home, alpha)


class Showcase:
    def __init__(self, size, fonts):
        self.size = size
        self.surface = skia.Surface(size, size)
        self.assembly = Assembly()
        self.polys = {
            n: Polygon(self.assembly.scene if n == 7 else load_scene(n)) for n in NINE
        }
        self.text = skia.Paint(AntiAlias=True)
        self.axis = skia.Paint(
            Color=0xFF617295,
            AntiAlias=True,
            Style=skia.Paint.kStroke_Style,
            StrokeWidth=0.0024,
        )
        self.faces = {}
        self.folder = fonts
        self.pictures = {}

    def face(self, kind, sz):
        if (kind, sz) not in self.faces:
            f = font_at(self.folder, kind, sz)
            f.setHinting(skia.FontHinting.kNone)
            self.faces[kind, sz] = f
        return self.faces[kind, sz]

    def label(self, c, runs, x, y, sz, a):
        if a < 0.005:
            return
        sets = [(txt, self.face(kind, sz), color) for txt, kind, color in runs]
        widths = [
            1.45 * sz if txt == "→" else font.measureText(txt) for txt, font, _ in sets
        ]
        offset = x - sum(widths) / 2
        for (txt, font, color), width in zip(sets, widths):
            self.text.setColor(color)
            self.text.setAlpha(round(255 * a))
            if txt == "→":
                # Open Sans builds do not all provide the arrow glyph.
                c.save()
                c.translate(offset + width / 2, y - 0.31 * sz)
                c.scale(sz, sz)
                path = skia.Path()
                path.addPoly(
                    [
                        (-0.44, -0.044),
                        (0.25, -0.044),
                        (0.067, -0.225),
                        (0.13, -0.29),
                        (0.43, 0),
                        (0.13, 0.29),
                        (0.067, 0.225),
                        (0.25, 0.044),
                        (-0.44, 0.044),
                    ],
                    True,
                )
                c.drawPath(path, self.text)
                c.restore()
            else:
                c.drawString(txt, offset, y, font, self.text)
            offset += width

    def captions(self, c, t):
        def ink(s):
            return (s, "Semibold", INK)

        def red(s):
            return (s, "Bold", RED)

        def dim(s):
            return (s, "Regular", SOFT)

        def n(c):
            return ("n", "BoldItalic", c)

        first = [ink("7 sides"), dim("→"), red("42"), ink(" congruent parts")]
        general = [
            n(INK),
            ink(" sides"),
            dim("→"),
            red("6"),
            n(RED),
            ink(" congruent parts"),
        ]
        lines = [
            (0, first, 58),
            (0.77, [red("One color"), dim(" = "), ink("one part")], 61),
            (1.99, [red("3"), ink(" copies")], 66),
            (3.16, [ink("3"), dim(" × "), ink("2"), dim(" = "), red("6")], 68),
            (5.14, [red("6"), ink(" parts per side")], 58),
            (7.87, general, 56),
            (10.47, [ink("Stack the copies")], 58),
            (12.61, general, 56),
            (14.87, [ink("Every regular "), n(INK), ink("-gon")], 56),
            (17.34, first, 58),
        ]
        for i, (start, line, sz) in enumerate(lines):
            end = lines[i + 1][0] if i + 1 < len(lines) else SECONDS + 1
            if not start <= t < end:
                continue
            aa = ease(t, start, start + 0.13) if i else 1.0
            bb = 1 - ease(t, end - 0.13, end)
            baseline = 954 if 14.87 <= t < 17.34 else 989
            self.label(c, line, 540, baseline + 9 * (bb - aa), sz, aa * bb)
        a = ease(t, 5.27, 5.62) * (1 - ease(t, 14.23, 14.60))
        if a:
            for nside, (x, y, _) in FOUR.items():
                self.label(
                    c,
                    [ink(str(nside)), dim(" × 6 = "), red(str(nside * 6))],
                    x,
                    y + 237,
                    41,
                    a,
                )
        if 14.87 <= t < 17.34:
            self.label(
                c,
                [red("6"), n(RED), ink(" congruent parts")],
                540,
                1016,
                46,
                ease(t, 14.98, 15.23) * (1 - ease(t, 16.98, 17.29)),
            )

    def intro(self, c, t):
        b = self.assembly
        if t <= 4.53:
            u = t * 5.26 / 4.53
            camera = b.camera(u)
        else:
            u = 5.26
            camera = b.pair.mix(b.wide, ease(t, 4.53, 5.42))
        if 3.9 < u < 5.26:
            alpha = ease(u, 3.9, 4.08) * (1 - ease(u, 5.07, 5.26))
            x = camera.point(b.origin).real
            self.axis.setAlpha(round(196 * alpha))
            for j in range(-14, 15):
                c.drawLine(x, j * 0.026 - 0.007, x, j * 0.026 + 0.007, self.axis)
        for i, q, alpha in b.copies(u):
            self.polys[7].piece(c, i, camera.project(q), alpha)

    def picture(self, n):
        """Cache a complete, unchanging dissection for camera moves."""
        if n not in self.pictures:
            source = MAIN if n == 7 else FOUR.get(n, NINE[n])
            side = round(self.size * source[2] / 1080)
            sf = skia.Surface(side, side)
            c = sf.getCanvas()
            c.clear(skia.ColorTRANSPARENT)
            c.translate(side / 2, side / 2)
            c.scale(side, -side)
            self.polys[n].group(c, 15.0, 1)
            self.pictures[n] = sf.makeImageSnapshot().withDefaultMipmaps()
        return self.pictures[n]

    def frame(self, t):
        c = self.surface.getCanvas()
        c.clear(skia.ColorWHITE)
        c.save()
        c.scale(self.size / 1080, self.size / 1080)
        for n in (13, 12, 11, 10, 9, 5, 6, 8, 7):
            if n > 8 and t < 14.24:
                continue
            x, y, size, alpha = panel(n, t)
            if alpha <= 0.002:
                continue
            c.save()
            c.translate(x, y)
            if t >= 14.18 or (n == 7 and t <= 0.43):
                if n > 8:
                    start = 14.76 + 0.085 * (n - 9)
                    c.rotate(-360 / n * (1 - ease(t, start, start + 0.96)))
                paint = skia.Paint(AntiAlias=True, Alphaf=alpha)
                c.drawImageRect(
                    self.picture(n),
                    skia.Rect.MakeXYWH(-size / 2, -size / 2, size, size),
                    skia.SamplingOptions(
                        skia.FilterMode.kLinear, skia.MipmapMode.kLinear
                    ),
                    paint,
                )
            else:
                c.scale(size, -size)
                if n == 7 and t < 5.42:
                    self.intro(c, t)
                else:
                    self.polys[n].group(c, t, alpha)
            c.restore()
        self.captions(c, t)
        c.restore()
        return self.surface.makeImageSnapshot()

    def export(self, output, fps, width, rate):
        output.parent.mkdir(exist_ok=True, parents=True)
        native = self.surface.makeImageSnapshot().colorType()
        fmt = {
            skia.ColorType.kRGBA_8888_ColorType: "rgba",
            skia.ColorType.kBGRA_8888_ColorType: "bgra",
        }[native]
        args = [
            "ffmpeg",
            "-v",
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
            "-vf",
            f"scale={width}:{width}:flags=lanczos:out_color_matrix=bt709:out_range=tv,format=yuv420p",
            "-an",
            "-filter_threads",
            "2",
            "-c:v",
            "libx264",
            "-preset",
            "medium",
            "-profile:v",
            "high",
            "-crf",
            "15",
            "-maxrate",
            f"{rate}M",
            "-bufsize",
            f"{rate}M",
            "-threads",
            "4",
            "-g",
            str(2 * fps),
            "-x264-params",
            "colorprim=bt709:transfer=bt709:colormatrix=bt709",
            "-colorspace",
            "bt709",
            "-color_primaries",
            "bt709",
            "-color_trc",
            "bt709",
            "-movflags",
            "+faststart",
            str(output),
        ]
        with subprocess.Popen(args, stdin=subprocess.PIPE) as proc:
            for i in range(fps * SECONDS):
                if i % fps == 0:
                    print(f"{i // fps} / {SECONDS} seconds", flush=True)
                proc.stdin.write(self.frame(i / fps).tobytes())
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError("Export failed")
        print(output, flush=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--fonts", type=Path, default=FONTS)
    p.add_argument(
        "--output", type=Path, default=ROOT / "build" / "beyond-the-heptagon.mp4"
    )
    p.add_argument("--width", type=int, default=1080)
    p.add_argument("--size", type=int, default=2160)
    p.add_argument("--fps", type=int, default=FPS)
    p.add_argument("--rate", type=int, default=16)
    args = p.parse_args()
    Showcase(args.size, args.fonts).export(args.output, args.fps, args.width, args.rate)
