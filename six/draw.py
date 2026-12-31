"""Regenerate the illustration using the same exact prototypes as stripes.py."""

from pathlib import Path

from stripes import D, Plan, percent

COLORS = ("#007B87", "#2257AD", "#593899", "#B53D57", "#E48132", "#D8AC45")


def vertices(poly):
    # Only the final drawing uses floating-point coordinates.
    out = []
    for point in poly:
        z = complex(point.n) / point.d
        out.append(f"{z.real * 153:.4f},{-z.imag * 153:.4f}")
    return " ".join(out)


def svg():
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1110" height="410" '
        'viewBox="0 0 1110 410" role="img" aria-labelledby="title desc">',
        '<title id="title">Packing a heptagon with six congruent pieces</title>',
        '<desc id="desc">A single striped piece, then six copies, then a finer '
        'version. Uncovered regions are white.</desc>',
        '<rect width="1110" height="410" fill="#f7f8fb"/>',
    ]
    for i, (m, copies) in enumerate([(4, 1), (4, 6), (16, 6)]):
        plan = Plan(m)
        lines.append(f'<g transform="translate({180 + i * 370} 177)">')
        lines.append(f'<polygon points="{vertices(D)}" fill="white"/>')
        proto = list(plan.prototype())
        for k in range(copies):
            paths = []
            for poly in proto:
                image = plan.turn(poly, k % 3)
                if k >= 3:
                    image = [z.conj() for z in image]
                paths.append(f"M{vertices(image)}Z")
            lines.append(f'<path fill="{COLORS[k]}" d="{"".join(paths)}"/>')
        lines.append(
            f'<polygon points="{vertices(D)}" stroke="#192A42" '
            'stroke-width="1.8" stroke-linejoin="round" fill="none"/>'
        )
        title = "One piece" if copies == 1 else percent(plan.coverage, 2) + "% covered"
        sub = f"{plan.count} convex patches"
        if copies == 6:
            sub += " per piece"
        lines.extend([
            '<g text-anchor="middle" font-family="DejaVu Sans, sans-serif">',
            f'<text y="185" font-weight="bold" font-size="23" fill="#192A42">{title}</text>',
            f'<text y="213" font-size="17" fill="#465978">{sub}</text>',
            "</g></g>",
        ])
    return "\n".join([*lines, "</svg>", ""])


if __name__ == "__main__":
    Path(__file__).with_name("packing.svg").write_text(svg())
