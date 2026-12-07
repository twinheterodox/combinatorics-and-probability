"""Verify the finite computations for Letac's unfair-dice conjecture."""

import argparse
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from importlib import import_module
from pathlib import Path

import gap_certificate
import positions_seven
import positions_six

HERE = Path(__file__).resolve().parent
COMPACT = ("2-4", "3-3", "2-5", "3-4")
DEFAULT_CASES = ("1-6", "1-7", *COMPACT)
REGIONS = {"2-4": 109, "3-3": 62, "3-4": 368, "2-5-large": 1306}
CHECKER = "de.uni_freiburg.informatik.ultimate.smtinterpol.proof.checker.Main"


def run_java(arguments, script=None):
    result = subprocess.run(
        ["java", *arguments],
        input=script,
        capture_output=True,
        text=True,
        check=False,
    )
    # Some JVMs announce inherited options even for a successful invocation.
    notices = (
        "Picked up JAVA_TOOL_OPTIONS:",
        "Picked up _JAVA_OPTIONS:",
        "NOTE: Picked up JDK_JAVA_OPTIONS:",
    )
    errors = [line for line in result.stderr.splitlines() if not line.startswith(notices)]
    if result.returncode or errors:
        detail = "\n".join(errors) or result.stdout[-1200:]
        raise RuntimeError(f"Java exited with status {result.returncode}. {detail}")
    return result.stdout.splitlines()


def check_archived(jar, destination, name, expected):
    script = destination / f"{name}.smt2"
    proof = HERE / "proofs" / f"{name}.prf.gz"
    output = run_java(["-Xmx1400m", "-cp", str(jar), CHECKER, "-q", str(script), str(proof)])
    if len(output) != 6 * expected:
        raise ValueError(f"{name} returned {len(output)} report lines for {expected} proofs")
    for i in range(0, len(output), 6):
        if output[i : i + 2] != ["valid", "holes=0"]:
            raise ValueError(f"{name}, proof {i // 6 + 1}: {output[i : i + 2]}")
    print(f"  {name}: {expected} valid, zero holes", flush=True)


def generate(case, destination):
    if case == "2-5":
        count = gap_certificate.export(destination)
        if count != 41:
            raise ValueError(f"expected 41 gap patterns, got {count}")
        return "gap-25", count + 1, count
    name = "cover-25" if case == "2-5-large" else "cover-" + case.replace("-", "")
    cover = HERE / "covers" / f"{name}.json"
    exporter = positions_six if case in ("2-4", "3-3") else positions_seven
    count = exporter.export(cover, destination)
    if count != REGIONS[case]:
        raise ValueError(f"{case} has {count} regions instead of {REGIONS[case]}")
    return name, 1, count


def solve_with_proof_checks(jar, script, expected):
    # SMTInterpol checks its proof on each unsatisfiable result. Printing the
    # entire proof as well is unnecessary for this alternative computation.
    lines = run_java(
        ["-Xmx1g", "-jar", str(jar), "-q", "-no-success", "-o", "proof-check-mode", "-smt2"],
        script.replace("(get-proof)\n", ""),
    )
    if lines != ["unsat"] * expected:
        raise ValueError(f"expected {expected} unsat answers, got {lines[:12]}")
    return expected


def check_large_cover(jar, destination, name, count, jobs):
    geometry = (destination / f"{name}-geometry.smt2").read_text()
    masses = (destination / f"{name}-mass.smt2").read_text()
    # Each push/pop scope is one region with the same mass axioms in force.
    header, *blocks = masses.split("(push 1)\n")
    end = "(check-sat)\n(get-proof)\n(pop 1)\n"
    if len(blocks) != count or any(not block.endswith(end) for block in blocks):
        raise ValueError("incomplete large-cover mass script")
    batches = [(geometry, 1)]
    for start in range(0, count, 36):
        group = blocks[start : start + 36]
        script = header + "".join("(push 1)\n" + x for x in group)
        batches.append((script, len(group)))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(solve_with_proof_checks, jar, code, n) for code, n in batches]
        tasks[0].result()
        print("  Complete position coverage verified", flush=True)
        completed = 0
        for index, task in enumerate(as_completed(tasks[1:]), 1):
            completed += task.result()
            if index % 10 == 0:
                print(f"  Verified {completed} of {count} mass systems", flush=True)
    if completed != count:
        raise ValueError("incomplete large-cover replay")
    print(f"  {completed} region contradictions verified with internal proof checking", flush=True)


def check_algebra(case):
    if case == "1-6":
        from one_six import audit
    else:
        from one_seven import audit
    audit()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--case",
        action="append",
        choices=(*DEFAULT_CASES, "2-5-large"),
        help="verify a single split (repeat for additional splits)",
    )
    parser.add_argument("--jar", type=Path, help="path to the SMTInterpol jar")
    parser.add_argument("--output", type=Path, help="keep the regenerated SMT-LIB statements here")
    parser.add_argument(
        "--jobs",
        type=int,
        default=1,
        help="concurrent Java processes for the optional 2-5-large replay",
    )
    args = parser.parse_args()
    cases = tuple(dict.fromkeys(args.case or DEFAULT_CASES))
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    jar = args.jar.expanduser().resolve() if args.jar else None
    if any(case in (*COMPACT, "2-5-large") for case in cases):
        if jar is None or not jar.is_file():
            parser.error("provide the SMTInterpol jar with --jar")
        if shutil.which("java") is None:
            parser.error("the Java runtime must be on PATH")
    if any(case in ("1-6", "1-7") for case in cases):
        try:
            import_module("flint")
        except ImportError as error:
            parser.error(f"the one-label cases require python-flint. {error}")
    with tempfile.TemporaryDirectory(prefix="letac-replay-") as temporary:
        destination = args.output or Path(temporary)
        archived = 0
        for case in cases:
            print(f"Verifying {case}", flush=True)
            if case in ("1-6", "1-7"):
                check_algebra(case)
                continue
            name, geometry, masses = generate(case, destination)
            if case == "2-5-large":
                check_large_cover(jar, destination, name, masses, args.jobs)
            else:
                for part, count in (("geometry", geometry), ("mass", masses)):
                    check_archived(jar, destination, f"{name}-{part}", count)
                    archived += count
    print(f"Verified {', '.join(cases)}.", flush=True)
    if archived:
        print(f"{archived} archived proofs checked, all valid with zero holes.", flush=True)


if __name__ == "__main__":
    main()
