"""Write an independent one-file certificate checker for boundary.py data.

Run python six/portable.py /tmp/check_boundaries.py. The resulting file
has no dependencies besides Python 3.10+.
"""

import sys
from pathlib import Path


def combine():
    root = Path(__file__).resolve().parent
    checker = (root / "boundary.py").read_text()
    algebra = (root.parent / "tools" / "cyclo.py").read_text()
    core = algebra[algebra.index("from functools") : algebra.index("def positive(")]
    prefix = checker[checker.index("import json") : checker.index("sys.path.insert")]
    entry = checker[checker.index("def require(") :]
    return (
        '"""Check a six-copy boundary certificate, including every missing region.\n\n'
        "For packings with gaps, pass --allow-gaps before the JSON file names.\n"
        'Built from tools/cyclo.py and six/boundary.py by six/portable.py.\n"""\n\n'
        + prefix.replace("import sys\n", "").rstrip()
        + "\n"
        + core
        + entry
    )


if __name__ == "__main__":
    Path(sys.argv[1]).write_text(combine())
