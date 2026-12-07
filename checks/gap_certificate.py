"""Export the 41 weight checks and 42 independent position checks for (2,5)."""

from itertools import combinations, product

from five_label_gaps import geometries, smt
from positions_six import add, assertion, combine, coordinate, declarations, subtract

DIMENSION = 5
ZERO = (0,) * DIMENSION
AXES = [tuple(int(i == j) for i in range(DIMENSION)) for j in range(DIMENSION)]
P = AXES[0]
G = [ZERO, *AXES[1:]]


def gap_region(edges):
    edge_set = set(edges)
    tests = []
    for i, j in combinations(range(5), 2):
        gap = subtract(subtract(G[j], G[i]), P)
        op = "=" if (i, j) in edge_set else "distinct"
        tests.append(f"({op} {coordinate(gap)} 0)")
    return combine("and", tests, "true")


def geometry_obligation(case):
    # Each chain starts at the smallest label in its component. Free coordinates
    # are p and the positions of all chain starts except the fixed origin.
    destinations = {j for i, j in case.edges}
    starts = sorted(set(range(5)) - destinations)
    if starts[0] != 0 or len(case.f[0]) != len(starts):
        raise ValueError("inconsistent chain dimensions")
    anchors = [P, *(G[j] for j in starts[1:])]

    def lift(form):
        if len(form) != len(anchors):
            raise ValueError("invalid number of chain coordinates")
        return tuple(sum(c * v[i] for c, v in zip(form, anchors)) for i in range(DIMENSION))

    # An actual position in this gap pattern must equal the claimed chain
    # representation for every fractional label. Also check that each formally
    # distinct pair of primary totals is distinct throughout the region.
    invalid = set()
    for form, actual in zip([*case.f, *case.g], [ZERO, P, *G], strict=True):
        delta = subtract(lift(form), actual)
        if any(delta):
            invalid.add(f"(distinct {coordinate(delta)} 0)")
    base = {add(f, g) for f, g in product(case.f, case.g)}
    omitted = {subtract(s, z) for s, z in combinations(sorted(base), 2)}

    # Include every once-propagated total, even a total arising only from
    # an endpoint-forbidden primary unit. This contains every optional
    # equality that could be omitted in the mass generator.
    differences = {subtract(x, y) for side in (case.f, case.g) for x, y in product(side, repeat=2)}
    secondary = {add(z, d) for z, d in product(base, differences)} - base
    comparisons = {subtract(t, z) for t, z in product(secondary, base)}
    omitted.update(d for d in comparisons if not case.possible(d))
    for d in omitted:
        invalid.add(f"(= {coordinate(lift(d))} 0)")
    return combine("or", sorted(invalid), "false")


def export(destination):
    cases = geometries()
    regions = [gap_region(c.edges) for c in cases]
    if len(regions) != len(set(regions)):
        raise ValueError("duplicate gap pattern")
    header = "(set-logic QF_LRA)"
    geometry = [header, *declarations((f"x{i}" for i in range(DIMENSION)), "Real")]
    geometry.append(assertion(f"(< 0 {coordinate(P)})"))
    for low, high in zip(G, G[1:]):
        geometry.append(assertion(f"(< {coordinate(low)} {coordinate(high)})"))
    geometry.append(assertion(f"(distinct {coordinate(P)} {coordinate(G[-1])})"))
    geometry.extend(
        (
            "(push 1)",
            assertion(f"(not {combine('or', regions, 'false')})"),
            "(check-sat)",
            "(get-proof)",
            "(pop 1)",
        )
    )
    mass = [header]
    for case, region in zip(cases, regions, strict=True):
        geometry.extend(
            (
                "(push 1)",
                assertion(region),
                assertion(geometry_obligation(case)),
                "(check-sat)",
                "(get-proof)",
                "(pop 1)",
            )
        )
        lines = smt(case).splitlines()
        if lines[0] != header or lines[-1] != "(check-sat)":
            raise ValueError("unexpected mass script")
        mass.extend(("(push 1)", *lines[1:], "(get-proof)", "(pop 1)"))
    destination.mkdir(parents=True, exist_ok=True)
    for name, lines in (("mass", mass), ("geometry", geometry)):
        (destination / f"gap-25-{name}.smt2").write_text("\n".join(lines) + "\n")
    return len(cases)
