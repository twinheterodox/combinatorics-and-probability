"""Reproduce the exact arithmetic checks and compare the complete transcript."""
from pathlib import Path
from subprocess import check_output
import sys

HERE = Path(__file__).resolve().parent
TESTS = ("check.py", "check_coordinates.py", "check_progression.py",
         "check_end_gap.py", "check_values.py", "check_mass.py", "check_positions.py")


def run():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
    transcript = []
    for name in TESTS:
        result = check_output([sys.executable, "-B", name], cwd=HERE, text=True)
        transcript.append(result)
        print(result, end="", flush=True)
    if "".join(transcript) != (HERE / "expected.txt").read_text(encoding="ascii"):
        raise SystemExit("Output differs from expected.txt.")
    print("All finite checks passed.")


if __name__ == "__main__":
    run()
