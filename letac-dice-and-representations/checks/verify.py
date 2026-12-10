"""Rebuild the finite lists and check the bounded and unrestricted certificates."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def run(script, *args):
    subprocess.run([sys.executable, "-B", str(HERE / script), *args], cwd=HERE, check=True)


def main():
    reference = json.loads((HERE / "three-representations.json").read_text())
    with TemporaryDirectory() as scratch:
        result = Path(scratch) / "rows.json"
        run("row_alphabets.py", "3", "--out", str(result))
        assert json.loads(result.read_text()) == reference
    run("crossing_certificate.py")
    run("cubic_check.py")
    run("full_rows.py")
    run("unrestricted_check.py")
    run("independent_crossings.py")


if __name__ == "__main__":
    main()
