"""Exact arithmetic used in the manuscript. Run with Python 3 and SymPy."""

from itertools import combinations_with_replacement

import sympy as sp


def check_norm_identity():
    u, f, v, g, ell = sp.symbols("u f v g ell")
    local_relation = u * g - f * v - ell * f * g
    square_identity = (u * g) ** 2 - (f * g) * (u * v + ell * u * g)
    assert sp.expand(square_identity - u * g * local_relation) == 0

    m_norm = f * g
    n_norm = f * v + ell**2 * f * g
    t_norm = u * v + ell**2 * f * v + ell**4 * f * g
    excess = (n_norm**2 - m_norm * t_norm).subs(u, f * (v + ell * g) / g)
    assert sp.factor(excess - ell * (ell - 1) * f**2 * v * g) == 0
    print("The polynomial square and the norm discrepancy agree identically.")


def multiply(left, right):
    """Multiply pairs representing x + y*a using a^2 = 1 - a."""
    x, y = left
    z, w = right
    return x * z + y * w, x * w + y * z - y * w


def check_golden_tables():
    a = (sp.sqrt(5) - 1) / 2
    assert sp.simplify(7 * a**4 - 1).is_positive
    # With either candidate for c, at most six incoming terms fit.
    expected = {
        ( -1, 2): {"u": {"b"}, "a": {"a", "bc"}, "b": {"bb"},
                   "c": {"ac", "bcc"}, "0": {"u", "ab", "bbc"}},
        (2, -3): {"u": {"b"}, "a": {"a"}, "b": {"bb", "ac"},
                  "c": {"bbc", "acc"}, "0": {"u", "ab"}},
    }
    for third_weight, expected_rows in expected.items():
        weights = {"u": (1, 0), "a": (0, 1), "b": (1, -1), "c": third_weight}
        rows = {name: set() for name in expected_rows}
        central_weights = dict(weights, **{"0": (0, 0)})
        targets = {}
        for name, central in central_weights.items():
            x, y = multiply(weights["a"], central)
            targets[(1 - x, -y)] = name
        assert len(targets) == len(central_weights)
        for size in range(1, 7):
            for labels in combinations_with_replacement(weights, size):
                total = tuple(sum(weights[label][i] for label in labels) for i in (0, 1))
                if total in targets:
                    rows[targets[total]].add("".join(labels))
        assert rows == expected_rows, (third_weight, rows)
    print("All predecessor lists agree for the two golden candidates and five row types.")


def check_complementary_products():
    b = sp.symbols("b")
    a = 1 - b
    e = a**2 + b**2
    h = 1 - a * b
    c = b / e
    j = 1 - c * b
    u, v = a * h, c * j

    # The written proof first pairs eight entries, then locates u, c and v.
    pairs = [(a, b), (a * b, h), (c * b, j), (a * j, c * h)]
    for left, right in pairs:
        assert sp.cancel(left + right - 1) == 0
    identities = [
        (j, a**2 / e),
        (a - e, b * (a - b)),
        (v / b, (a / e)**2),
        (v / a, a * b / e**2),
        (h - a, b**2),
        (j - h, b * (a - c)),
        (u + v - 1, -b * (a - c)**2),
        (c + v - 1, c * (1 - h) - (a - c) * j),
        (u - v, (a - c) * (1 - b * (a + c))),
    ]
    for left, right in identities:
        assert sp.cancel(left - right) == 0
    print("The four complementary pairs and the identities locating u, c and v agree.")

    # Independently eliminate the three remaining entries over Q[b].
    def poly(expr):
        return sp.Poly(expr, b, domain=sp.QQ)

    numerators = [
        poly(x * y)
        for x in (e, a * e, b)
        for y in (e, b * e, h * e, a**2)
    ]
    degrees = []
    common = poly(0)
    k = poly(2 * b**3 - 4 * b**2 + 4 * b - 1)
    for index in (6, 8, 11):
        candidate = poly(1)
        for companion in numerators[1:]:
            candidate *= numerators[0] - numerators[index] - companion
        assert not candidate.is_zero
        for factor in (poly(b), poly(b - 1), poly(e)):
            while candidate.rem(factor).is_zero:
                candidate = candidate.exquo(factor)
        degrees.append(candidate.degree())
        common = sp.gcd(common, candidate).monic()
        if index == 8:
            assert common == (k * (k + poly(b))).monic()
    assert degrees == [33, 21, 39]
    assert common == k.monic()
    assert k == poly(b - a * e)
    print("Complementary products have degrees 33, 21, 39 and common factor 2b^3-4b^2+4b-1.")


if __name__ == "__main__":
    check_norm_identity()
    check_golden_tables()
    check_complementary_products()
