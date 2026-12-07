"""Exact check of the (1,7) split using python-flint.

Five interior masses solve (a I + E)d = 1. The lower endpoint and Yu's
unit subset constrain the masses. Two rows using the same interior source
force a further unit subset containing their target masses.
"""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product

from flint import fmpq_poly, fmpz_mat, fmpz_poly

from one_six import ONE, X, candidates, determinant, subset_sums

LABELS = range(5)
PERMS = list(permutations(LABELS))
QZERO = fmpq_poly([])
QONE = fmpq_poly([1])
QX = fmpq_poly([0, 1])


def graphs():
    # Sort row degrees first. Within a fixed degree sequence only permutations
    # of equal-degree vertices can identify two of the remaining matrices.
    relabel = {
        p: [sum(1 << j for j in LABELS if m & (1 << p[j])) for m in range(32)] for p in PERMS
    }
    for degrees in combinations_with_replacement(range(1, 5), 5):
        perms = [p for p in PERMS if all(degrees[i] == degrees[p[i]] for i in LABELS)]
        options = [
            [m for m in range(1, 32) if m.bit_count() == deg and not m & (1 << i)]
            for i, deg in enumerate(degrees)
        ]
        seen = set()
        for graph in product(*options):
            if graph in seen:
                continue
            orbit = {tuple(relabel[p][graph[p[i]]] for i in LABELS) for p in perms}
            if not orbit.isdisjoint(seen):
                raise ArithmeticError("overlapping graph orbits")
            seen.update(orbit)
            yield graph, len(orbit) * (len(PERMS) // len(perms))


def cramer(graph):
    E = fmpz_mat([[int(bool(mask & (1 << j))) for j in LABELS] for mask in graph])
    D = (-E).charpoly()
    numerators = []
    for j in LABELS:
        shifted = fmpz_mat(E)
        for i in LABELS:
            shifted[i, j] += 1
        # Adding the all-ones column before taking the characteristic
        # polynomial gives D + the replacement determinant, by multilinearity.
        numerators.append((-shifted).charpoly() - D)
    return D, numerators


def inverse(v, g):
    gcd, factor, _ = fmpq_poly(v).xgcd(g)
    if gcd != QONE:
        raise ArithmeticError("expected an invertible residue")
    return factor % g


def rational_key(polys):
    return tuple(tuple(p.coeffs()) for p in polys)


def singular_line(graph, g):
    # In each singular case an invertible four-by-four minor certifies
    # nullity one. Use the omitted coordinate itself as the free scalar.
    M = [
        [QX if i == j else fmpq_poly([int(bool(mask & (1 << j)))]) for j in LABELS]
        for i, mask in enumerate(graph)
    ]
    for omitted, free in product(LABELS, repeat=2):
        rows = [i for i in LABELS if i != omitted]
        cols = [j for j in LABELS if j != free]
        sub = [[M[i][j] for j in cols] for i in rows]
        minor = fmpq_poly(determinant(sub)) % g
        if not minor:
            continue
        inv = inverse(minor, g)
        origin, slope = [QZERO] * 5, [QZERO] * 5
        slope[free] = QONE
        for k, j in enumerate(cols):
            for vector, rhs in ((origin, [QONE] * 4), (slope, [-M[i][free] for i in rows])):
                replaced = [
                    [v if c != k else rhs[h] for c, v in enumerate(row)]
                    for h, row in enumerate(sub)
                ]
                vector[j] = (determinant(replaced) * inv) % g
        for i in LABELS:
            along = sum((v * w for v, w in zip(M[i], slope)), QZERO) % g
            if along:
                raise ArithmeticError("computed direction is not in the kernel")
            value = sum((v * w for v, w in zip(M[i], origin)), QZERO) % g
            if value != QONE:
                return None
        return origin, slope
    raise ArithmeticError("singular nullity greater than one")


def singular_values(graph, g):
    line = singular_line(graph, g)
    if line is None:
        return []
    origin, slope = line
    offsets, slopes = subset_sums(origin), subset_sums(slope)
    right_endpoint = (1 - QX + QX**2) % g
    total_targets = [(1 - j * (1 - QX)) % g for j in range(3)]
    answers = {}
    for k in range(1, 32):
        offset = right_endpoint - offsets[k]
        if not slopes[k] and offset:
            continue
        for m, target in product(range(32), total_targets):
            other = target - offsets[m]
            if not slopes[m] and other:
                continue
            if not slopes[k] and not slopes[m]:
                raise ArithmeticError("endpoint and total leave a free parameter")
            if slopes[k]:
                value = (offset * inverse(slopes[k], g)) % g
            else:
                value = (other * inverse(slopes[m], g)) % g
            if (slopes[m] * value - other) % g:
                continue
            masses = [(u + value * v) % g for u, v in zip(origin, slope)]
            answers[rational_key(masses)] = masses
    return answers.values()


def shared_source_check(graph, g, masses, case, counts):
    sums = subset_sums(masses)
    for i, row in enumerate(graph):
        if (QX * masses[i] + sums[row]) % g != QONE:
            raise ArithmeticError("weights violate an interior row")
    # The five entries are strictly below one. Even if their signs and
    # integrality are left unrestricted, the remaining cases contradict
    # the lower endpoint collision.
    if any(m == 1 for m in masses):
        return
    target = (1 - QX + QX**2) % g
    ends = [k for k in range(1, 32) if sums[k] == target]
    if not ends:
        return
    unit_targets = [1 - j * (1 - QX) for j in range(3)]
    if not any(s in unit_targets for s in sums):
        return
    counts[case] += 1
    all_nonconstant = all(m.degree() > 0 for m in masses)
    if all_nonconstant:
        counts[case + ", all interiors nonconstant"] += 1
    # A sum-one subset containing B_lower and B_i must have interior sum
    # a or 2a-1 according to whether it also uses the upper endpoint.
    allowed = 0
    for mask, s in enumerate(sums):
        if s == QX or s == 2 * QX - 1:
            allowed |= mask
    for k in ends:
        counts["lower endpoint choices"] += 1
        if all_nonconstant:
            counts["lower endpoint choices, all interiors nonconstant"] += 1
        if all(not (row & k) or (allowed & (1 << i)) for i, row in enumerate(graph)):
            raise ArithmeticError(("surviving placement test", graph, g, masses, k))


def audit():
    counts = Counter()
    singular_sizes = []
    for graph, orbit in graphs():
        counts["graph classes"] += 1
        counts["labelled graphs"] += orbit
        D, N = cramer(graph)
        common = D
        for v in N:
            common = common.gcd(v)
        for factor in candidates(common):
            counts["singular systems"] += 1
            g = fmpq_poly(factor)
            system_counts = Counter()
            for masses in singular_values(graph, g):
                shared_source_check(graph, g, masses, "singular candidates", system_counts)
            counts.update(system_counts)
            singular_sizes.append(system_counts["singular candidates, all interiors nonconstant"])

        sums = subset_sums(N)
        bound = (ONE - X + X**2) * D
        factors = {tuple(f.coeffs()) for v in sums[1:] for f in candidates(bound - v)}
        for key in factors:
            factor = fmpz_poly(list(key))
            den = D % factor
            if not den:
                continue
            targets = {tuple(((1 - j * (1 - X)) * den % factor).coeffs()) for j in range(3)}
            if not any(tuple((s % factor).coeffs()) in targets for s in sums):
                continue
            g = fmpq_poly(factor)
            inv = inverse(den, g)
            masses = [(fmpq_poly(v) * inv) % g for v in N]
            shared_source_check(graph, g, masses, "nonsingular candidates", counts)
    expected = {
        "graph classes": 6874,
        "labelled graphs": 15**5,
        "singular systems": 4,
        "nonsingular candidates": 131,
        "singular candidates": 28,
        "lower endpoint choices": 218,
        "nonsingular candidates, all interiors nonconstant": 115,
        "singular candidates, all interiors nonconstant": 19,
        "lower endpoint choices, all interiors nonconstant": 185,
    }
    if counts != expected:
        raise ArithmeticError(f"unexpected (1,7) enumeration counts {counts}")
    if sorted(singular_sizes) != [2, 3, 5, 9]:
        raise ArithmeticError(f"unexpected counts for the four singular systems {singular_sizes}")
    print(dict(counts))
    print("Assignments with irrational interiors in each singular system:", sorted(singular_sizes))
    print("All lower endpoint choices excluded.")


if __name__ == "__main__":
    audit()
