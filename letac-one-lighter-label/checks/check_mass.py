"""Exact arithmetic and finite checks of the weight and coefficient bounds."""
from fractions import Fraction as F
from random import Random
from itertools import product

from check import counts, get, norm, reflected
from check_end_gap import div_u

assert __debug__


def recurrence():
    # Compute the majorant in two ways. The second uses integers a_j
    # satisfying R_j = 64*a_j/(85*4**j), with no running sum.
    R = [F(i, 85) for i in (64, 16, 4, 1)] + [F(1, 68)]
    a = [1, 1, 1, 1, 5]
    running = R[0]
    for j in range(5, 53):
        assert R[-1]/4 + R[-2]/16 >= R[-2]/8
        R.append(R[-1]/4 + R[-2]/16 + R[-3]/8 + 3*R[-4]/64 + running/128)
        running += R[j-4]
        a.append(a[-1] + a[-2] + 8*a[-3] + 12*a[-4]
                 + 8*sum(4**(j-5-i)*a[i] for i in range(j-4)))
        assert R[j] == F(64*a[j], 85*4**j)
        counts['majorant recurrence comparisons'] += 1
    T = [1-sum(R[4:j+1]) for j in range(53)]
    assert T[8] == F(19781, 21760) > F(4, 5)
    assert T[51] == F(75744441741620292828511963059,
                      6734393813712468695451235778560) > F(1, 100)
    assert T[52] < 0
    assert min(F(4*5**5, 5*6), F(4*4**6, 5*5), F(4**9, 100*5)) > 300
    for q in range(4, 61):
        M = sum(F(1, q**i) for i in range(4))
        assert F(q+1, q**4)/M == F(1, q*(q*q+1)) <= R[4]
        for h in range((q+1)//2, q-1):
            assert F(q+2*h, q**3) <= F(1, 8)
            assert F(q*q-h*(q-h), q**4) <= F(3, 64)
        # h=q-2 gives the largest k=1,2 multipliers in this range.
        z = [F(1, q**i)/M for i in range(4)] + [F(q+1, q**4)/M]
        for j in range(5, 52):
            joint = max(z[-1]/q + z[-2]/q**2, 2*z[-2]/q**2)
            z.append(joint + (3*q-4)*z[-3]/q**3
                     + (q*q-2*(q-2))*z[-4]/q**4 + sum(z[:-4])/(8*q**2))
            assert z[j] <= R[j]
            if (q, j) != (4, 5):
                assert q**j*T[j] > 300*(q+1)
            counts['degree and unit count comparisons'] += 1


def power_times(P, U, k):
    """Multiply or divide by the kth power of a unit polynomial."""
    if k < 0:
        for _ in range(-k):
            P = div_u(P, U)
    else:
        for _ in range(k):
            P = [sum(P[i-u] for u in U if u <= i) for i in range(len(P))]
    return P


def filtered(P, U, t, last):
    # Compute V^3 P/U^4 first, then multiply successively by U.
    V = [u for u in U if u < t]
    rows = {-1: power_times(power_times(P, V, 3), U, -4)}
    for k in range(last+1):
        rows[k] = power_times(rows[k-1], U, 1)
    return rows


def comparison():
    # Use full norm polynomials in the two orientations. J here is an
    # integer series which need not be binary, so test only the identity.
    rng = Random(607)
    for _ in range(130):
        t = rng.randrange(3, 10)
        s = t+rng.randrange(1, 11)
        m = s+t
        d = rng.randrange(5, 12)
        U = {0, m}
        for u in range(1, m//2+1):
            if u != t and (u == 1 or rng.randrange(2)):
                U.update((u, m-u))
        U = sorted(U)
        e = [1]*4 + [rng.randrange(-5, 6) for _ in range(d-3)]
        C = [1]+[rng.randrange(2) for _ in range(d*t)]
        N = norm(U, t, e)
        assert sum(N) == sum(x * len(U)**(d-i) for i, x in enumerate(e))
        J = reflected(C, N)
        forward, reverse = (filtered(P, U, t, d-2) for P in (C, J))
        for j in range(5, d+1):
            assert e[j] == sum(
                e[i]*(get(forward[j-i-2], j*t-i*s) - reverse[j-i-2][(j-i)*t])
                for i in range(j))
            counts['filtered norm coefficient identities'] += 1


def coupled_digits():
    # Exhaust the local binary conditions without prescribing the unit set.
    pairs = set()
    for c, lower, upper, yb in product((0, 1), repeat=4):
        if yb > c or (yb and lower) or c-lower+upper not in (0, 1):
            continue
        pairs.add((upper, c-3*yb))
    assert pairs == {(0, -2), (0, 0), (0, 1), (1, 0), (1, 1)}
    counts['allowed pairs of differences'] += len(pairs)


def local_bounds():
    # Choose disjoint translates below 2t. In the first 2t slots,
    # C contains the copies U+x^t and J contains U+x^s. Add common
    # unused bits at and above t. Beyond 2t use independent bits.
    rng = Random(1402)
    for t in range(3, 11):
        for s in range(t+1, 2*t+4):
            m = t+s
            for r in range(1, t):
                for extra in (set(), {2*r, m-2*r}, {m//2, m-m//2}):
                    U = sorted({0, r, m-r, m} | extra)
                    if U[1] != r or t in U or 2*t in U:
                        continue
                    q = len(U)
                    h = sum(u > t for u in U)
                    occupied = set()
                    b = []
                    for i in range(t):
                        block = {i+v for v in U+[s, t]}
                        if not (block & occupied) and 2*t not in {i+v for v in U}:
                            b.append(i)
                            occupied.update(block)
                    assert b[0] == 0
                    C, J = ([0]*(7*t+1) for _ in range(2))
                    for P, y in ((C, t), (J, s)):
                        for i in b:
                            for v in U+[y]:
                                if i+v < 2*t:
                                    P[i+v] = 1
                        P[2*t+1:] = [rng.randrange(2) for _ in range(5*t)]
                    for i in range(t, 2*t):
                        if i not in occupied:
                            C[i] = J[i] = rng.randrange(2)
                    C[2*t] = 1
                    for i in range(2*t):
                        assert J[i] == C[i] - int(i-t in b) + int(i-s in b)
                    for P in (C, J):
                        div = div_u(P, U)
                        assert div[:t] == [int(i in b) for i in range(t)]
                        for i in range(2*t):
                            assert 0 <= sum(get(div, i-u) for u in U if u > t) <= P[i]
                    f, g = (filtered(P, U, t, 5) for P in (C, J))
                    assert g[-1][t] == g[0][2*t] == 0
                    for w in range(-1, 2*t):
                        D, E = get(f[-1], w-s), get(f[0], w)
                        assert D == int(w-s in b)
                        assert E == get(C, w)-3*sum(w-u in b for u in U if u > t)
                        assert not D or abs(E) <= 1
                        counts['coupled coefficient tests'] += 1
                    bounds = (1, 2, q+2*h, q*q-h*(q-h),
                              q**3//8, q**4//8, q**5//8)
                    for k, bound in zip(range(-1, 6), bounds):
                        n = (k+2)*t
                        assert all(abs(get(f[k], i)-g[k][n]) <= bound for i in range(-1, n))
                        counts['local coefficient bound tests'] += 1


def reflected_weights():
    # Relax the product constraint to weights in quarters for which all
    # sums from units alone are <= 1. Keep every eligible pair (i,u).
    rng = Random(872)
    for t in range(3, 13):
        for s in range(t+1, 3*t):
            m = t+s
            for r in range(1, t):
                U = [0, r, m-r, m]
                b = {}
                totals = [0]*(5*m)
                for i in range(4*m):
                    available = 4-max(totals[i+u] for u in U)
                    w = rng.randrange(available+1)
                    if w:
                        b[i] = w
                        for u in U:
                            totals[i+u] += w
                groups = {}
                for i in b:
                    for u in U:
                        j = i+t-u
                        if 0 < b.get(j, 0) < 4:
                            groups.setdefault(j, []).append(i)
                for j, indices in groups.items():
                    assert len(indices) == len(set(indices))
                    assert all(j+s-i in U for i in indices)
                    assert sum(b[i] for i in indices) <= totals[j+s] <= 4
                    counts['reflected groups of weights'] += 1
                    counts['groups with multiple assignments'] += int(len(indices) > 1)


if __name__ == "__main__":
    recurrence()
    comparison()
    coupled_digits()
    local_bounds()
    reflected_weights()
    for name, count in sorted(counts.items()):
        print(f"{name} = {count}")
