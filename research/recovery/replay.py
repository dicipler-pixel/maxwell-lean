"""Run all recovery checks in an isolated directory and compare the committed tables."""

import argparse
import csv
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="write all logs and tables in a new folder"
    )
    args = parser.parse_args()
    if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
        raise RuntimeError("Python assertions must remain enabled")
    with tempfile.TemporaryDirectory() as tmp:
        output = args.out.resolve() if args.out else Path(tmp)
        if args.out:
            output.mkdir(parents=True, exist_ok=False)
        for name in (
            "verify",
            "maxwell",
            "envelope",
            "finite",
            "third-run",
            "finite-pulse",
            "design",
            "profile",
        ):
            print("Running", name, flush=True)
            with (output / (name + ".txt")).open("w") as log:
                subprocess.run(
                    [sys.executable, str(ROOT / (name + ".py"))],
                    cwd=output,
                    stdout=log,
                    env=dict(os.environ, OPENBLAS_NUM_THREADS="1"),
                    check=True,
                )
        for name in ("grid.csv", "pulse.csv", "three-runs.csv"):
            with (output / name).open() as a, (ROOT / "expected" / name).open() as b:
                for i, (x, y) in enumerate(
                    zip(csv.reader(a), csv.reader(b), strict=True), start=1
                ):
                    if x != y:
                        raise ValueError(f"{name} row {i} differs, inspect with --out")
        if (output / "verify.txt").read_text() != (
            ROOT / "expected/verify.txt"
        ).read_text():
            raise ValueError("exact example output differs")
        print("All scripts completed. Three tables and the example receipt match.")


if __name__ == "__main__":
    main()
