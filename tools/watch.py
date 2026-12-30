"""Make the local movie index with small stills from the vector scenes."""

import json
from argparse import ArgumentParser
from base64 import b64encode
from pathlib import Path

import skia
from build import EXAMPLES, FIXED, ROOT
from compare import Comparison
from film import Film
from scene import load_scene
from walkthrough import FONTS, Walkthrough


def thumb(frame):
    scaled = frame.resize(120, 120, skia.SamplingOptions(skia.FilterMode.kLinear))
    blob = scaled.encodeToData(skia.kJPEG, 88)
    return "data:image/jpeg;base64," + b64encode(bytes(blob)).decode("ascii")


def poster(n, k):
    return Film(load_scene(n, k), 240).frame(0)


def make_catalog(fonts):
    labels = {
        3: "Triangle",
        4: "Square",
        5: "Pentagon",
        6: "Hexagon",
        7: "Heptagon",
        8: "Octagon",
        9: "Nonagon",
        10: "Decagon",
    }
    catalog = []

    def add(key, title, sub, frame):
        catalog.append({"key": key, "title": title, "sub": sub, "image": thumb(frame)})

    def add_polygon(n, k):
        add(f"{n}-{k}", labels.get(n, f"{n}-gon"), f"{k} congruent parts", poster(n, k))

    add_polygon(7, 42)
    add(
        "how-42-fits",
        "How 42 fits",
        "Build the heptagon",
        Walkthrough(fonts).frame(5.08),
    )
    for fixed, key, title, sub in (
        (False, "six-per-side", "Six per side", "5, 6, 7 and 8 sides"),
        (True, "forty-two", "Keep 42 parts", "6, 7, 12 and 14 sides"),
    ):
        panels = Comparison(fonts / "OpenSans-Semibold.ttf", fixed)
        add(key, title, sub, panels.frame(0))
    for n in EXAMPLES:
        if n != 7:
            add_polygon(n, 6 * n)
    for n in FIXED:
        add_polygon(n, 42)
    return catalog


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "videos" / "hd")
    parser.add_argument("--fonts", type=Path, default=FONTS)
    args = parser.parse_args()
    source = Path(__file__).with_name("screen.html").read_text()
    data = json.dumps(make_catalog(args.fonts), separators=(",", ":"))
    args.output.mkdir(exist_ok=True, parents=True)
    (args.output / "watch.html").write_text(source.replace("__MOVIES__", data))
