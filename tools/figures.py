"""Export the original vector figures. Optional PNG exports use Inkscape."""

from argparse import ArgumentParser
from math import degrees
from subprocess import run

from build import EXAMPLES, ROOT, directory
from scene import load_scene


def svg(scene, focus):
    u = scene.scale * 1200
    data = "".join(
        "M" + " ".join(f"{p.real * u:.6f},{-p.imag * u:.6f}" for p in loop) + "Z"
        for loop in scene.loops
    )
    title = f"Regular {scene.n}-gon in {scene.k} congruent parts"
    if focus:
        title += " with one part highlighted"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 1200 1200" width="1200" height="1200">',
        f"<title>{title}</title>",
        "<desc>Each copy of the same path moves as a unit. Copies may be reflected.</desc>",
        f'<defs><path id="one" d="{data}"/></defs>',
        '<rect width="1200" height="1200" fill="white"/>',
    ]
    if not focus:
        out.append("<style>.all:has(use:hover) use:not(:hover){opacity:.12}</style>")
    out.append(
        '<g class="all" stroke="#1B1436" stroke-opacity=".28" stroke-width=".51" stroke-linejoin="round">'
    )
    for p in scene.pieces:
        pose = p.home
        x = 600 + 1200 * pose.center.real
        y = 600 - 1200 * pose.center.imag
        transform = f"translate({x:.7f} {y:.7f}) rotate({-degrees(pose.angle):.9f})"
        if pose.flip == -1:
            transform += " scale(-1 1)"
        color = p.color
        stroke = ""
        if focus:
            if p == scene.focus:
                color = "DF1643"
                stroke = ' stroke="#9D1137" stroke-opacity=".9" stroke-width="1.0"'
            else:
                color = ["DDDFE6", "E7E8EE", "F0F1F5"][p.i % 3]
                stroke = ' stroke="white" stroke-opacity=".84"'
        out.append(
            f'<use xlink:href="#one" id="part-{p.i + 1}" transform="{transform}" fill="#{color}"{stroke}/>'
        )
    out.extend(["</g>", "</svg>"])
    return "\n".join(out) + "\n"


def generate(n, png=False):
    scene = load_scene(n)
    for focus in (False, True):
        name = "bars-focus" if focus else "bars"
        path = directory(n) / (name + ".svg")
        path.write_text(svg(scene, focus))
        if png:
            thumb = ROOT / "gallery" / "thumbnails" / f"{n}-{6 * n}-{name}.png"
            thumb.parent.mkdir(exist_ok=True)
            for width, target in [(1200, path.with_suffix(".png")), (312, thumb)]:
                run(
                    [
                        "inkscape",
                        str(path),
                        f"--export-width={width}",
                        f"--export-filename={target}",
                    ],
                    check=True,
                )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="*", type=int, default=EXAMPLES)
    parser.add_argument("--png", action="store_true")
    args = parser.parse_args()
    for n in args.n:
        generate(n, args.png)
