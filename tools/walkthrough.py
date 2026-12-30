"""Render the nine-second guided construction of the 42-part heptagon."""

from argparse import ArgumentParser
from math import degrees
from pathlib import Path

import skia
from assembly import Assembly
from film import ROOT, Film
from scene import ease

FONTS = Path("/usr/share/fonts/truetype/open-sans")

RESULT = ("3 × 2 × 7 = 42", "Congruent parts of a regular heptagon")
CAPTIONS = [
    (0.0, RESULT),
    (0.61, ("One part", "All the red patches move together.")),
    (2.27, ("3 copies", "Shift one left and one right.")),
    (3.58, ("3 × 2 = 6", "Reflect the three across the line.")),
    (5.49, ("7 positions", "Rotate by one seventh of a turn.")),
    (7.88, RESULT),
]


def font_at(folder, weight, size):
    face = skia.Typeface.MakeFromFile(str(folder / f"OpenSans-{weight}.ttf"))
    if not face:
        raise ValueError("Supply the folder with both Open Sans fonts via --fonts")
    font = skia.Font(face, size)
    font.setSubpixel(True)
    font.setEdging(skia.Font.Edging.kAntiAlias)
    return font


class Walkthrough(Film):
    def __init__(self, folder=FONTS):
        self.build = Assembly()
        super().__init__(self.build.scene, 1440)
        self.title = font_at(folder, "Semibold", 73)
        self.body = font_at(folder, "Regular", 45)
        self.title_ink = skia.Paint(Color=0xFF17223C, AntiAlias=True)
        self.body_ink = skia.Paint(Color=0xFF4E5F7E, AntiAlias=True)
        self.guide = skia.Paint(
            Color=0xFF52678D,
            AntiAlias=True,
            Style=skia.Paint.kStroke_Style,
            StrokeWidth=0.0028,
        )
        self.edge = skia.Path()
        self.edge.addPoly([(z.real, z.imag) for z in self.scene.frame], True)

    def captions(self, c, t):
        for i, (start, caption) in enumerate(CAPTIONS):
            if i > 0 and t < start:
                continue
            end = CAPTIONS[i + 1][0] if i + 1 < len(CAPTIONS) else 10
            if t > end:
                continue
            a = 1.0 if i == 0 else ease(t, start, start + 0.108)
            a *= 1 - ease(t, end - 0.108, end)
            for line, face, ink, y in [
                (caption[0], self.title, self.title_ink, 1261),
                (caption[1], self.body, self.body_ink, 1341),
            ]:
                ink.setAlpha(round(255 * a))
                x = (self.size - face.measureText(line)) / 2
                c.drawString(line, x, y, face, ink)

    def frame(self, t):
        c = self.surface.getCanvas()
        c.clear(skia.ColorWHITE)
        c.save()
        c.translate(720, 608)
        c.scale(1216, -1216)
        camera = self.build.camera(t)
        # The guide line is on the world mirror axis once the camera settles.
        axis = ease(t, 3.90, 4.08) * (1 - ease(t, 5.1, 5.26))
        if axis:
            x = camera.point(self.build.origin).real
            self.guide.setAlpha(round(176 * axis))
            self.guide.setStrokeWidth(0.0025)
            for j in range(-14, 15):
                c.drawLine(x, j * 0.026 - 0.007, x, j * 0.026 + 0.007, self.guide)
        rim = ease(t, 5.98, 6.18) * (1 - ease(t, 7.83, 8.07))
        if rim:
            self.guide.setStrokeWidth(0.0022)
            self.guide.setAlpha(round(58 * rim))
            c.save()
            c.scale(camera.zoom, camera.zoom)
            c.translate(-camera.at.real, -camera.at.imag)
            c.drawPath(self.edge, self.guide)
            c.restore()
        for i, pose, alpha in self.build.copies(t):
            q = camera.project(pose)
            if abs(q.flip) < 1.0e-5:
                continue
            c.save()
            c.translate(q.center.real, q.center.imag)
            c.rotate(degrees(q.angle))
            c.scale(q.scale * q.flip, q.scale)
            self.fills[i].setAlpha(round(alpha * 255))
            c.drawPath(self.path, self.fills[i])
            self.outline.setAlpha(round(62 * alpha))
            self.outline.setStrokeWidth(0.00046 / q.scale)
            c.drawPath(self.path, self.outline)
            c.restore()
        c.restore()
        self.captions(c, t)
        return self.surface.makeImageSnapshot()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fonts", type=Path, default=FONTS)
    parser.add_argument("--output", type=Path, default=ROOT / "videos")
    args = parser.parse_args()
    Walkthrough(args.fonts).export(args.output / "how-42-fits.mp4", 60)
