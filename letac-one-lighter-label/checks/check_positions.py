"""Finite checks for the two-ended count in Section 9."""
from collections import Counter
from itertools import product
from math import comb

from check_end_gap import div_u

assert __debug__
counts = Counter()


def quotient_tests():
    # Truncate both orientations at r. The lighter term starts later.
    for r in range(1, 10):
        for d in (5, 6, 51, 52, 53, 70):
            norm = [1] + [0]*r
            for _ in range(d):
                norm = [v + (norm[i-r] if i >= r else 0)
                        for i, v in enumerate(norm)]
            assert norm[r] == d
            for bits in product((0, 1), repeat=r-1):
                c = [1, *bits, 1]
                h = []
                for i, digit in enumerate(c):
                    h.append(digit - sum(norm[j]*h[i-j] for j in range(1, i+1)))
                assert h[r] == 1-d < 0 and h[:r] == c[:r]
                counts['quotient separation identities'] += 1


def offsets():
    # The coefficients at 2r depend only on the digits at 0, r and 2r.
    for r in range(1, 12):
        for u2, c2 in ((0, 0), (0, 1), (1, 1)):
            u = [0, r] + ([2*r] if u2 else [])
            f = [int(i in (0, r)) for i in range(2*r)] + [c2]
            for j in range(70):
                f = div_u(f, u)
                if j >= 2:
                    assert f[2*r] == c2 + comb(j+1, 2) - (j+1)*u2 > 0
                    counts['second offset coefficient tests'] += 1


def distances(y, r, d):
    out = [j*y+w*r for j in range(1, d) for w in (0, 1)]
    out.extend(j*y+2*r for j in range(2, d-1))
    assert len(out) == len(set(out)) == 3*d-5
    assert max(out) == (d-1)*y+r < d*y
    return set(out)


def positions():
    # Relax the hypotheses to just the distance and residue restrictions.
    for r in range(1, 14):
        for t in range(r+1, 6*r+1):
            for s in range(t+1, 7*r+1):
                if 2*r in (t, s):
                    continue
                for d in (52, 53, 54, 60):
                    left, right = distances(t, r, d), distances(s, r, d)
                    n = (d-1)*(t+s)+2*r
                    reflected = {n-i for i in right}
                    assert left & reflected == {max(left)}
                    assert len(left | reflected) == 6*d-11 >= 301
                    assert 0 < min(left | reflected) and max(left | reflected) < n
                    assert max(left) < min(n+1-i for i in right)
                    counts['two-ended position configurations'] += 1


if __name__ == "__main__":
    quotient_tests()
    offsets()
    positions()
    for name, count in sorted(counts.items()):
        print(f"{name} = {count}")
