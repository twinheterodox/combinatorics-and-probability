"""Enumerate the five-label gap patterns and their necessary weight equations."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def primitive(row):
    divisor = gcd(*row) or 1
    return tuple(v // divisor for v in row)


def restrict(row, eq):
    """Eliminate the first pivot of eq=0 with a positive common scale."""
    if not any(eq):
        return row
    k = next(j for j, v in enumerate(eq) if v)
    p = eq[k]
    sign = 1 if p > 0 else -1
    return tuple(sign * (p * v - row[k] * e) for j, (v, e) in enumerate(zip(row, eq)) if j != k)


def open_cone(rows):
    """Fourier-Motzkin over Q for a system of strict homogeneous inequalities."""
    current = {primitive(r) for r in rows}
    while current:
        if any(not any(r) for r in current):
            return False
        lower = [r for r in current if r[-1] > 0]
        upper = [r for r in current if r[-1] < 0]
        new = {r[:-1] for r in current if not r[-1]}
        for a, b in product(lower, upper):
            new.add(primitive(tuple(a[-1] * y - b[-1] * x for x, y in zip(a[:-1], b[:-1]))))
        current = new
    return True


def partitions(labels, blocks=()):
    if not labels:
        yield blocks
        return
    i, *tail = labels
    for k in range(len(blocks)):
        yield from partitions(tail, blocks[:k] + (blocks[k] + (i,),) + blocks[k + 1 :])
    yield from partitions(tail, blocks + ((i,),))


class Geometry:
    def __init__(self, chains):
        dim = len(chains)
        zero = (0,) * dim
        p = (1,) + (0,) * (dim - 1)
        self.f = (zero, p)
        g = [None] * 5
        for index, chain in enumerate(chains):
            for height, j in enumerate(chain):
                g[j] = (height,) + tuple(int(k == index) for k in range(1, dim))
        self.g = tuple(g)
        self.positive = (p, *(minus(b, a) for a, b in zip(g, g[1:])))
        edges = tuple(sorted(edge for chain in chains for edge in zip(chain, chain[1:])))
        self.edges = edges
        self.nonzero = (
            minus(g[-1], p),
            *(
                minus(minus(g[j], g[i]), p)
                for i, j in combinations(range(5), 2)
                if (i, j) not in edges
            ),
        )

    @cache
    def possible(self, eq):
        # The strict order gives an open set in the equation's subspace.
        # Finitely many nonzero linear forms cannot vanish on all of it.
        if any(not any(restrict(row, eq)) for row in self.nonzero):
            return False
        return open_cone(restrict(row, eq) for row in self.positive)


def join(op, terms, identity):
    terms = list(terms)
    if not terms:
        return identity
    if len(terms) == 1:
        return terms[0]
    return "(" + op + " " + " ".join(terms) + ")"


def smt(geo):
    F, G = geo.f, geo.g
    header = ["(set-logic QF_LRA)"]
    conditions = []

    def declare(name, sort):
        header.append(f"(declare-const {name} {sort})")
        return name

    def require(formula):
        conditions.append(f"(assert {formula})")

    a, c = declare("a", "Real"), declare("c", "Real")
    P = (a, c)
    Q = ("(- 1 a)", *(declare(f"d{i}", "Real") for i in range(1, 4)), "(- 1 c)")
    W = P + Q
    for w in W:
        require(f"(< 0 {w} 1)")
    require("(<= a c)")
    pairargs = defaultdict(list)
    H = {}
    for i, j in product(range(2), range(5)):
        h = H[i, j] = declare(f"h{i}_{j}", "Real")
        pairargs[plus(F[i], G[j])].append(h)
        require(f"(< 0 {h} {P[i]})")
        require(f"(< {h} {Q[j]})")
        require(f"(< (+ {P[i]} {Q[j]}) (+ 1 {h}))")
    require("(= (- h0_4 h1_0) (- a c))")
    require("(<= (* 4 h0_0) 1)")
    require("(<= (* 4 h1_4) 1)")

    def ordering(xs, ys, guard=None):
        for i, j in combinations(range(len(xs)), 2):
            for relation in ("<", "="):
                expr = f"(= ({relation} {xs[i]} {xs[j]}) ({relation} {ys[i]} {ys[j]}))"
                require(f"(=> {guard} {expr})" if guard else expr)

    for i in range(2):
        ordering(Q, [H[i, j] for j in range(5)])
    for j in range(5):
        ordering(P, [H[i, j] for i in range(2)])
    if not geo.edges:
        for weight, values in (
            ("a", [H[0, j] for j in range(5)]),
            ("(- c a)", [f"(- {H[1, j]} {H[0, j]})" for j in range(5)]),
            ("(- 1 c)", [f"(- {Q[j]} {H[1, j]})" for j in range(5)]),
        ):
            ordering(("0", *Q, "1"), ("0", *values, weight), f"(> {weight} 0)")

    shift = minus(F[-1], G[-1])
    banned = (
        set(F) | set(G) | {plus(x, shift) for x in G},
        set(F) | set(G) | {minus(x, shift) for x in F},
    )
    primaries = (
        {minus(s, g) for s, g in product(pairargs, G)} - banned[0],
        {minus(s, f) for s, f in product(pairargs, F)} - banned[1],
    )
    units = ({}, {})

    def bit(side, pos):
        if pos in banned[side]:
            return "false"
        if pos not in units[side]:
            units[side][pos] = declare(f"u{side}_{len(units[side])}", "Bool")
        return units[side][pos]

    def row(s, primary):
        indices = [(1, minus(s, f)) for f in F] + [(0, minus(s, g)) for g in G]
        return tuple(
            bit(side, v) if not primary or v in primaries[side] else "false" for side, v in indices
        )

    def terms(bits):
        return [f"(ite {b} {w} 0)" for b, w in zip(bits, W) if b != "false"]

    masks = {s: row(s, True) for s in pairargs}
    for s, hs in pairargs.items():
        require("(= 1 " + join("+", hs + terms(masks[s]), "0") + ")")
    primary_a, primary_b = primaries
    propagated = {plus(u, g) for u, g in product(primary_a, G)}
    propagated.update(plus(f, v) for f, v in product(F, primary_b))
    for u, v in product(sorted(primary_a), sorted(primary_b)):
        s = plus(u, v)
        if s in masks:
            require(f"(not (and {bit(0, u)} {bit(1, v)}))")
        elif s in propagated:
            active = join("or", (b for b in row(s, True) if b != "false"), "false")
            require(f"(not (and {bit(0, u)} {bit(1, v)} {active}))")

    for s in sorted(propagated - set(masks)):
        certain = terms(row(s, True))
        if len(certain) > 1:
            require("(<= " + join("+", certain, "0") + " 1)")
        mask = row(s, False)
        subtotal = join("+", terms(mask), "0")
        options = ["(= sw 0)", "(= sw 1)"]
        for z, base in masks.items():
            if geo.possible(minus(s, z)):
                options.append(
                    join("and", (f"(= {v} {w})" for v, w in zip(mask, base) if v != w), "true")
                )
        require("(let ((sw " + subtotal + ")) " + join("or", options, "false") + ")")
    return "\n".join(header + conditions + ["(check-sat)"]) + "\n"


def geometries():
    candidates = [Geometry(c) for c in partitions(range(5))]
    cases = [s for s in candidates if s.possible(s.f[0])]
    assert len(candidates) == 52 and len(cases) == 41 and len({c.edges for c in cases}) == 41
    return sorted(cases, key=lambda g: (len(g.edges), g.edges))
