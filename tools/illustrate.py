"""Explanatory vector diagrams for the rings and the finite board argument."""

from cmath import exp, pi
from math import sin
from pathlib import Path

from boards import tile

ROOT = Path(__file__).resolve().parents[1] / "proof"


def sheet(w, h, title):
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" role="img">',
        f"<title>{title}</title>",
        '<rect width="100%" height="100%" fill="#fff"/>',
        '<g font-family="system-ui, sans-serif" fill="#1c2e4e" text-anchor="middle">',
    ]


def label(x, y, text, size=18, bold=False):
    return f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{650 if bold else 400}">{text}</text>'


def picture(name, out):
    (ROOT / name).write_text("\n".join(out + ["</g></svg>"]) + "\n")


def rings():
    out = sheet(1000, 514, "One rotation region in the hexagon and the nonagon")
    for n, cx in [(6, 250), (9, 750)]:
        odd = n % 2
        N = 2 * n if odd else n
        s = exp(2j * pi / N)
        limit = n - 2 if odd else n // 2 - 1
        scale = 210 * sin(pi / N) / sin((limit + 1) * pi / N)

        def W(a, l, s=s):
            return sum(s**j for j in range(a, a + l))

        def draw(points, fill, stroke="#FFFFFF", width=1.6, cx=cx, scale=scale):
            pts = [complex(cx, 229) + scale * z.conjugate() for z in points]
            coords = " ".join(f"{z.real:.4f},{z.imag:.4f}" for z in pts)
            out.append(
                f'<polygon points="{coords}" fill="{fill}" stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"/>'
            )

        for l in range(1, limit + 1):
            for a in range(N):
                vertices = [W(a + 1, l - 1), W(a, l), W(a, l + 1), W(a + 1, l)]
                tri = odd and l == limit and a % 2
                if tri:
                    vertices.pop(2)
                if a <= odd:
                    fill = "#df2457" if tri else ["#3375c7", "#27aaa4"][(a + l) % 2]
                else:
                    fill = "#f1d5db" if tri else ["#d6dfed", "#e5ecf4"][(a + l) % 2]
                draw(vertices, fill)
        draw([W((1 + odd) * i, limit + 1) for i in range(n)], "none", "#425876", 1.5)
        out.append(f'<circle cx="{cx}" cy="229" r="4" fill="#142b4b"/>')
        out.append(label(cx, 469, "Hexagon" if n == 6 else "Nonagon", 23, True))
        out.append(label(cx, 496, "2 rhombi" if n == 6 else "13 rhombi and 1 triangle"))
    picture("rings.svg", out)


def board():
    out = sheet(
        970, 450, "Three notches, each two cells wide, and nine bars of length three"
    )
    offsets = (0, 2, 4)
    for panel, cx in enumerate([60, 548]):

        def rect(x, y, w, h, color, space=2.1, cx=cx):
            a, b = cx + 44 * x, 384 - 44 * (y + h)
            out.append(
                f'<rect x="{a + space}" y="{b + space}" width="{44 * w - 2 * space}" height="{44 * h - 2 * space}" rx="3" fill="{color}"/>'
            )

        for x in range(8):
            for y in range(8 - x):
                rect(x, y, 1, 1, "#e2e9f3")
        if panel:
            for x, y, dx, dy in tile(9, 3, offsets):
                rect(x, y, 1 + 2 * dx, 1 + 2 * dy, "#3777bf" if dx else "#139490")
                for j in (1, 2):
                    a = cx + (x + j * dx) * 44
                    b = 384 - (y + j * dy) * 44
                    x1, y1 = a + dy * 4, b - dx * 4
                    out.append(
                        f'<path d="M{x1},{y1}l{36 * dy},{-36 * dx}" stroke="white" stroke-opacity=".6" stroke-width="1.8"/>'
                    )
        for p in offsets:
            for i, j in [(0, 0), (1, 0), (0, 1)]:
                rect(p + i, 6 - p + j, 1, 1, "#de305b")
        for i in range(8):
            out.append(label(cx + 44 * i + 22, 408, str(i), 16))
            out.append(label(cx - 18, 368 - 44 * i, str(i), 16))
        out.append(
            label(
                cx + 176,
                439,
                "Three notches" if panel == 0 else "Nine horizontal or vertical bars",
                19,
                True,
            )
        )
    picture("board.svg", out)


if __name__ == "__main__":
    rings()
    board()
