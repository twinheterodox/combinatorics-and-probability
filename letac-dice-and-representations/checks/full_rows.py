"""Enumerate every unit-sum row for a specified, normalized cubic weight table."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod


ONE = (1, 0, 0)
FIRST = (0, 1, 0)
B = (1, -1, 0)


def evaluate(coefficients, x):
    value = 0
    for c in reversed(coefficients):
        value = value * x + c
    return value


@lru_cache(None)
def root_interval(m):
    low, high = Fraction(0), Fraction(1)
    assert evaluate(m, low) < 0 < evaluate(m, high)
    for _ in range(80):
        mid = (low + high) / 2
        if evaluate(m, mid) > 0:
            high = mid
        else:
            low = mid
    return low, high


def lower_bound(v, m):
    low, high = root_interval(m)
    return sum(s * (low if s >= 0 else high) ** i for i, s in enumerate(v))


def field_weights(m, c, d):
    def times_a(v):
        return (-m[0] * v[2], v[0] - m[1] * v[2], v[1] - m[2] * v[2])
    top = (ONE, B, tuple(c) + (0,) * (3-len(c)), tuple(d) + (0,) * (3-len(d)))
    return top + tuple(times_a(v) for v in top)


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def all_rows(m, c, d):
    weights = field_weights(m, c, d)
    lower = [lower_bound(v, m) for v in weights]
    assert min(lower) > 0
    bounds = [int(1/v) for v in lower]
    # Eliminate three counts by Cramer's rule. Leave the cheapest four loops.
    choices = []
    for i, j, k in combinations(range(1, 8), 3):
        cofactors = (cross(weights[j], weights[k]), cross(weights[k], weights[i]),
                     cross(weights[i], weights[j]))
        determinant = dot(weights[i], cofactors[0])
        if determinant:
            free = tuple(t for t in range(1, 8) if t not in (i, j, k))
            choices.append((prod(1+bounds[t] for t in free), free, (i,j,k),
                            determinant, cofactors))
    _, free, solved, determinant, cofactors = min(choices)
    rows = {(0,)}
    for entries in product(*(range(1+bounds[i]) for i in free)):
        remainder = tuple(ONE[t] - sum(n * weights[i][t] for i,n in zip(free,entries))
                          for t in range(3))
        numerators = [dot(row, remainder) for row in cofactors]
        if any(n % determinant or n // determinant < 0 for n in numerators):
            continue
        counts = dict(zip(free, entries))
        counts.update((i, n // determinant) for i, n in zip(solved, numerators))
        rows.add(tuple(i for i in sorted(counts) for _ in range(counts[i])))
    return rows


if __name__ == "__main__":
    import json
    from collections import Counter
    from pathlib import Path

    root = Path(__file__).resolve().parent
    known = json.loads((root / "three-representations.json").read_text())["survivors"]
    hist = Counter()
    for case in known:
        rows = all_rows(tuple(case["minimal"]), case["c"], case["d"])
        short = {(0,), *(tuple(i+1 for i in row) for row in case["rows"])}
        assert {r for r in rows if len(r) <= 3} == short
        hist[max(map(len,rows))] += 1
    assert dict(hist) == {3:14,4:25,5:18,6:5,7:4}
    print("Complete maximum row lengths across the 66 palettes:", sorted(hist.items()))
    gram = all_rows((-1,1,0,1), (1,-1,1), (-3,1,5))
    print("Gram example, complete rows (0..7):", sorted(gram))
