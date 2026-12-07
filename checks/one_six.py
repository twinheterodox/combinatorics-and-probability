"""Exact (1,6) check with python-flint, using all labelled graphs.

The four interior equations are (x I + E)d = 1. Cramer's rule gives
d_i = N_i/D in the nonsingular case. The two subset sums give
successive necessary conditions in Q[x].
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from flint import fmpq_poly, fmpz_poly

ZERO = fmpz_poly([])
ONE = fmpz_poly([1])
X = fmpz_poly([0, 1])
PERMUTATIONS = [
    (p, (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)))
    for p in permutations(range(4))
]


def determinant(matrix):
    total = ZERO
    for perm, sign in PERMUTATIONS:
        term = ONE
        for i, j in enumerate(perm):
            term = term * matrix[i][j]
            if not term:
                break
        total = total + sign * term
    return total


def subset_sums(polys):
    sums = [ZERO]
    for p in polys:
        sums.extend([s + p for s in sums])
    return sums


def sign_changes(seq, where):
    signs = [v > 0 for p in seq if (v := p(where)) != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))


@lru_cache(maxsize=None)
def inside_factors(coeffs):
    p = fmpz_poly(list(coeffs))
    if not p:
        raise ArithmeticError("zero polynomial cannot restrict an endpoint")
    accepted = []
    for g, _ in p.factor()[1]:
        if g.degree() < 2 or g.leading_coefficient() != 1:
            continue
        chain = [fmpq_poly(g), fmpq_poly(g.derivative())]
        while rem := divmod(chain[-2], chain[-1])[1]:
            chain.append(-rem)
        if sign_changes(chain, 0) > sign_changes(chain, 1):
            accepted.append(g)
    return accepted


def candidates(p):
    return inside_factors(tuple(map(int, p.coeffs())))


def audit():
    stats = Counter()
    forced_ones = Counter()
    leftovers = set()
    choices = [[m for m in range(1, 16) if not m & (1 << i)] for i in range(4)]
    for masks in product(*choices):
        stats["labelled graphs"] += 1
        matrix = [
            [X if i == j else ONE if m & (1 << j) else ZERO for j in range(4)]
            for i, m in enumerate(masks)
        ]
        D = determinant(matrix)
        N = [
            determinant([[ONE if j == k else v for j, v in enumerate(row)] for row in matrix])
            for k in range(4)
        ]
        # A consistent singular system must annihilate all four replacements.
        singular = D
        for numerator in N:
            singular = singular.gcd(numerator)
        for g in candidates(singular):
            leftovers.add(("singular", masks, str(g)))

        sums = subset_sums(N)
        first = {
            tuple(map(int, g.coeffs()))
            for v in sums[1:]
            for g in candidates(v - (ONE - X + X * X) * D)
        }
        for coeffs in sorted(first):
            g = fmpz_poly(list(coeffs))
            denominator = D % g
            if not denominator:
                continue
            stats["nonsingular graph/minimal-polynomial pairs after endpoint row"] += 1
            if not any(not ((v + (k * (ONE - X) - ONE) * D) % g) for v in sums for k in range(3)):
                continue
            stats["after subset summing to one"] += 1
            residues = [v % g for v in N]
            if denominator in residues:
                forced_ones[str(g)] += 1
                continue
            leftovers.add(("nonsingular", masks, str(g)))
    print(dict(stats))
    for g, count in sorted(forced_ones.items()):
        print(f"{count} labelled cases, minimal polynomial {g}, forced interior value 1")
    print("surviving singular or nonsingular cases:", len(leftovers))
    for item in sorted(leftovers):
        print(item)
    expected = {
        "labelled graphs": 2401,
        "nonsingular graph/minimal-polynomial pairs after endpoint row": 4966,
        "after subset summing to one": 348,
    }
    if stats != expected or sum(forced_ones.values()) != 348 or leftovers:
        raise ArithmeticError("the (1,6) enumeration differs from its reported counts")


if __name__ == "__main__":
    audit()
