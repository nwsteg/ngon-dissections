"""Build an offline vector player from the same scene descriptions as the films."""

import json
from pathlib import Path

from build import EXAMPLES, FIXED, ROOT
from scene import load_scene


def point(z):
    return [round(z.real, 10), round(z.imag, 10)]


def export(scene):
    shape = "".join(
        "M" + " ".join(f"{z.real:.6f},{z.imag:.6f}" for z in loop) + "Z"
        for loop in scene.loops
    )
    poses = []
    for p in scene.pieces:
        poses.append(
            {
                "id": p.i,
                "color": "#" + p.color,
                "home": point(p.home.center),
                "angle": round(p.home.angle, 11),
                "flip": p.home.flip,
                "grid": point(p.grid),
                "wave": round(p.wave, 8),
            }
        )
    return {
        "n": scene.n,
        "k": scene.k,
        "shape": shape,
        "loops": len(scene.loops),
        "target": scene.target,
        "scale": scene.scale,
        "spot": scene.spot,
        "grid": scene.grid_scale,
        "turn": scene.turn_scale,
        "pieces": poses,
        "focus": scene.focus.i,
    }


def main():
    data = {
        f"{n}-{k}": export(load_scene(n, k))
        for n, k in [(n, 6 * n) for n in EXAMPLES] + [(n, 42) for n in FIXED]
    }
    template = Path(__file__).with_name("player.html").read_text()
    payload = json.dumps(data, ensure_ascii=True, separators=(",", ":"))
    (ROOT / "explore.html").write_text(template.replace("__SCENES__", payload))


if __name__ == "__main__":
    main()
