"""Make smaller 1080-square H.264 downloads from the 1440-square masters."""

import argparse
import subprocess
from pathlib import Path

from check_films import check


def compress(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [
            "ffmpeg",
            "-loglevel",
            "error",
            "-threads",
            "2",
            "-filter_threads",
            "1",
            "-i",
            str(source),
            "-vf",
            "scale=1080:1080:flags=lanczos:out_color_matrix=bt709",
            "-an",
            "-c:v",
            "libx264",
            "-crf",
            "18",
            "-maxrate",
            "13M",
            "-bufsize",
            "9M",
            "-preset",
            "veryfast",
            "-threads",
            "2",
            "-pix_fmt",
            "yuv420p",
            "-colorspace",
            "bt709",
            "-color_primaries",
            "bt709",
            "-color_trc",
            "bt709",
            "-movflags",
            "+faststart",
            "-y",
            str(target),
        ],
        check=True,
    )
    check(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path)
    for source in parser.parse_args().paths:
        compress(source, source.parent / "hd" / source.name)
