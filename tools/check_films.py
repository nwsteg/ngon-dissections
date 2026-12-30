"""Decode the square films and check timing, sample margins and the loop seam."""

import argparse
import json
import subprocess
from pathlib import Path


def check(path, seconds=9):
    streams = json.loads(
        subprocess.check_output(
            ["ffprobe", "-v", "error", "-show_streams", "-of", "json", str(path)]
        )
    )["streams"]
    if len(streams) != 1:
        raise ValueError("Expected one silent video stream")
    stream = streams[0]
    size = stream["width"]
    if size not in (1080, 1440):
        raise ValueError("Expected a 1080 or 1440 square export")
    for key, value in {
        "codec_name": "h264",
        "pix_fmt": "yuv420p",
        "avg_frame_rate": "60/1",
        "nb_frames": str(60 * seconds),
        "height": size,
    }.items():
        if stream[key] != value:
            raise ValueError(f"Unexpected {key} in {path}")
    if float(stream["duration"]) != seconds:
        raise ValueError("Unexpected clip duration")
    # Decode all frames and retain a small set of images for visual checks.
    samples = (
        [0, 135, 231, 285, 351, 445, 539]
        if seconds == 9
        else [0, 100, 155, 263, 339, 399, 490, 597, 706, 790, 845, 972, 1079]
    )
    select = "+".join(f"eq(n\\,{i})" for i in samples)
    side = 180
    pixels = subprocess.check_output(
        [
            "ffmpeg",
            "-v",
            "error",
            "-xerror",
            "-threads",
            "2",
            "-filter_threads",
            "1",
            "-i",
            str(path),
            "-vf",
            f"select='{select}',scale={side}:{side}:flags=area",
            "-fps_mode",
            "passthrough",
            "-pix_fmt",
            "rgb24",
            "-f",
            "rawvideo",
            "-",
        ]
    )
    step = side * side * 3
    if len(pixels) != len(samples) * step:
        raise ValueError("Missing sample frames")
    frames = [pixels[j : j + step] for j in range(0, len(pixels), step)]
    for frame in frames:
        if min(frame) > 175:
            raise ValueError("Empty frame")
        for idx in range(side * side):
            x, y = divmod(idx, side)
            if (
                min(x, y, side - 1 - x, side - 1 - y) < 2
                and min(frame[3 * idx : 3 * idx + 3]) < 245
            ):
                raise ValueError("Non-white margin")
    diff = sum(abs(a - b) for a, b in zip(frames[0], frames[-1])) / step
    if diff > 2:
        raise ValueError("Visible loop seam")
    print(
        f"{path.name}: {size}x{size}, 60 fps, {60 * seconds} frames. Mean seam difference {diff:.3f}/255.",
        flush=True,
    )
    return frames


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=int, choices=[9, 18], default=9)
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args()
    for path in args.paths:
        check(path, args.seconds)
