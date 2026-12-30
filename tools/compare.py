"""Render four synchronized views for five through eight sides."""

from argparse import ArgumentParser
from pathlib import Path

import skia
from film import ROOT, Film
from scene import load_scene


class Comparison(Film):
    """Reuse the same poses and native paths as the four single films."""

    def __init__(self, font_path, fixed=False):
        self.size = 1440
        self.surface = skia.Surface(self.size, self.size)
        sides = [6, 7, 12, 14] if fixed else [5, 6, 7, 8]
        self.panels = [Film(load_scene(n, 42 if fixed else None), 632) for n in sides]
        font = skia.Typeface.MakeFromFile(str(font_path))
        if not font:
            raise ValueError("Supply a semibold Open Sans font using --font")
        self.label = skia.Font(font, 38)
        self.label.setSubpixel(True)
        self.label.setEdging(skia.Font.Edging.kAntiAlias)
        self.sides = skia.Paint(AntiAlias=True, Color=0xFF526178)
        self.parts = skia.Paint(AntiAlias=True, Color=0xFF131C30)
        self.light = skia.Paint(AntiAlias=True, Color=0xFFE0E4EB)
        self.marker = skia.Paint(AntiAlias=True, Color=0xFFB6BCC6)

    def frame(self, t):
        canvas = self.surface.getCanvas()
        canvas.clear(skia.ColorWHITE)
        canvas.drawRect(skia.Rect.MakeXYWH(719, 54, 2, 1332), self.light)
        canvas.drawRect(skia.Rect.MakeXYWH(54, 719, 1332, 2), self.light)
        for i, panel in enumerate(self.panels):
            x = 369 + 702 * (i % 2)
            y = (i // 2) * 708 + 12
            canvas.drawImage(panel.frame(t), x - 316, y + 2)
            left, right = f"{panel.scene.n} sides", f"{panel.scene.k} parts"
            a, b = self.label.measureText(left), self.label.measureText(right)
            sep = x + (a - b) / 2
            canvas.drawString(left, sep - a - 28, y + 666, self.label, self.sides)
            canvas.drawCircle(sep, y + 654, 4, self.marker)
            canvas.drawString(right, sep + 28, y + 666, self.label, self.parts)
        return self.surface.makeImageSnapshot()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--font",
        type=Path,
        default=Path("/usr/share/fonts/truetype/open-sans/OpenSans-Semibold.ttf"),
    )
    parser.add_argument("--poster", type=Path)
    parser.add_argument(
        "--fixed",
        action="store_true",
        help="Compare four dissections with exactly 42 parts",
    )
    args = parser.parse_args()
    film = Comparison(args.font, args.fixed)
    if args.poster:
        film.frame(0).save(str(args.poster), skia.kPNG)
    else:
        film.export(
            ROOT / "videos" / ("forty-two.mp4" if args.fixed else "six-per-side.mp4"),
            60,
        )
