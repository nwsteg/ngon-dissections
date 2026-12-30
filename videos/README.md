# Dissection films

The videos are silent nine-second loops. Each MP4 is 1080 × 1080 at 60 fps.
The [offline player](https://github.com/nwsteg/ngon-dissections/raw/refs/heads/main/explore.html)
lets you slow down by dragging the time slider, or click any patch to track
its whole part.

| Start here | What to watch for | Download |
| --- | --- | --- |
| **Heptagon** | All 42 parts turn and stack in one place. | [MP4 · 10.1 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/7-42.mp4) |
| **How 42 fits** | Three shifted copies, a reflection and seven positions. | [MP4 · 4.0 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/how-42-fits.mp4) |
| **Six per side** | Compare 30, 36, 42 and 48 parts in sync. | [MP4 · 9.2 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/six-per-side.mp4) |
| **Keep 42 parts** | Compare 6, 7, 12 and 14 sides in sync. | [MP4 · 8.2 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/forty-two.mp4) |

## Six parts per side

| Polygon | Congruent parts | Video | Coordinates |
| --- | ---: | --- | --- |
| Triangle | 18 | [MP4 · 1.2 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/3-18.mp4) | [JSON](../gallery/3-18/bars.json) |
| Square | 24 | [MP4 · 1.0 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/4-24.mp4) | [JSON](../gallery/4-24/bars.json) |
| Pentagon | 30 | [MP4 · 9.6 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/5-30.mp4) | [JSON](../gallery/5-30/bars.json) |
| Hexagon | 36 | [MP4 · 2.1 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/6-36.mp4) | [JSON](../gallery/6-36/bars.json) |
| Heptagon | 42 | [MP4 · 10.1 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/7-42.mp4) | [JSON](../gallery/7-42/bars.json) |
| Octagon | 48 | [MP4 · 2.8 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/8-48.mp4) | [JSON](../gallery/8-48/bars.json) |
| Nonagon | 54 | [MP4 · 9.3 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/9-54.mp4) | [JSON](../gallery/9-54/bars.json) |
| Decagon | 60 | [MP4 · 3.8 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/10-60.mp4) | [JSON](../gallery/10-60/bars.json) |
| 11-gon | 66 | [MP4 · 9.3 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/11-66.mp4) | [JSON](../gallery/11-66/bars.json) |
| 12-gon | 72 | [MP4 · 4.6 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/12-72.mp4) | [JSON](../gallery/12-72/bars.json) |
| 13-gon | 78 | [MP4 · 9.3 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/13-78.mp4) | [JSON](../gallery/13-78/bars.json) |

## Keep the count at 42

In the 12-gon each part consists of two strips on opposite sides. The
[gallery](../gallery/#hold-the-count-at-42) explains the pairing. The same
heptagon belongs to both families.

| Polygon | Congruent parts | Video | Coordinates |
| --- | ---: | --- | --- |
| Hexagon | 42 | [MP4 · 2.3 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/6-42.mp4) | [JSON](../gallery/6-42/bars.json) |
| Heptagon | 42 | [MP4 · 10.1 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/7-42.mp4) | [JSON](../gallery/7-42/bars.json) |
| 12-gon | 42 | [MP4 · 4.7 MB](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/12-42.mp4) | [JSON](../gallery/12-42/bars.json) |

## How the films work

**How 42 fits** starts with the whole heptagon and isolates one red part.
At 3.2 seconds three translates fit side by side. At 5.1 seconds the mirrored
group fills six positions. The group turns about the center, leaving one
copy at each seventh of a turn. See the [placement rule](../gallery/7-42/).

Each silent dissection loop in the tables begins with a regular polygon. The parts separate,
turn to face the same way and line up. At 3.9 seconds the copies occupy
a grid. At 5.8 seconds they sit exactly on top of one another. Watch one
color to see which patches belong together.

Each copy has a distinct color. The camera changes magnification for all
copies together. A mirrored part turns over like a sheet of paper, seen in
orthographic projection. The completed dissection is exact. During the
demonstration parts can pass over one another.

## Reproduce the films

The renderer reads the [coordinate files](../gallery/) directly. The geometry
checks use only the Python standard library. Rendering also needs
[Skia for Python](https://github.com/kyamagu/skia-python), FFmpeg with
libx264 and ffprobe.

```sh
python -m pip install skia-python==144.1
python tools/film.py 7 --size 1440 --fps 60
python tools/check_films.py videos/7-42.mp4
```

For a short test use `python tools/film.py 7 --size 480 --fps 24 --output build`.
For all the masters run

```sh
python tools/film.py 3 4 5 6 7 8 9 10 11 12 13 --size 1440 --fps 60
python tools/film.py --fixed --size 1440 --fps 60
python tools/walkthrough.py
python tools/compare.py
python tools/compare.py --fixed
python tools/check_films.py videos/*.mp4
python tools/encode.py videos/*.mp4
```

To rebuild the small animated preview on the project page, use a build
of FFmpeg with libwebp enabled.

```sh
ffmpeg -i videos/hd/7-42.mp4 -vf "fps=18,scale=480:480:flags=lanczos" -an -c:v libwebp_anim -compression_level 3 -quality 78 -loop 0 -y videos/heptagon.webp
```

The two comparisons use Open Sans Semibold. If your system stores the
font elsewhere, pass its path with `--font` to `tools/compare.py`.
The walkthrough uses both Open Sans Regular and Semibold. Pass the
folder containing `OpenSans-Regular.ttf` and `OpenSans-Semibold.ttf` to
`tools/walkthrough.py` with `--fonts`.

For the [offline player](../explore.html), use `python tools/explorer.py`.
It redraws the shapes in the browser and needs no external assets.

The tests in [test_motion.py](../tests/test_motion.py) check every camera
position, including the shared scale, the stack and the return to the first
frame. The video checker decodes the exports and checks timing, sample
frames and average pixel difference across the loop seam.

Inspired by [Cinna Davis’s heptagon animation](https://x.com/1337isnot1337/status/2138311656354529551).
These are fresh renders of the examples in this repository.
