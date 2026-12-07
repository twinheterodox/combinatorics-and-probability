"""Construct the position and weight statements for splits (2,4) and (3,3)."""

import json
from fractions import Fraction
from functools import lru_cache


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def restriction(flat):
    # Stored rows have distinct pivots and are zero in every other pivot column.
    equations = []
    for row in flat:
        pivot = next(k for k, v in enumerate(row) if v)
        if any(prev[pivot] or row[j] for j, prev in equations):
            raise ValueError("matrix is not in reduced echelon form")
        equations.append((pivot, tuple(Fraction(v, row[pivot]) for v in row)))

    @lru_cache(maxsize=None)
    def reduce_form(form):
        result = list(form)
        for pivot, equation in equations:
            if result[pivot]:
                multiple = result[pivot]
                result = [a - multiple * b for a, b in zip(result, equation, strict=True)]
        return tuple(result)

    return reduce_form


def combine(operator, entries, identity):
    terms = list(entries)
    if not terms:
        return identity
    if len(terms) == 1:
        return terms[0]
    return f"({operator} {' '.join(terms)})"


def coordinate(form):
    terms = []
    for i, c in enumerate(form):
        if c:
            term = f"x{i}" if abs(c) == 1 else f"(* {abs(c)} x{i})"
            terms.append(f"(- {term})" if c < 0 else term)
    return combine("+", terms, "0")


def assertion(formula):
    return f"(assert {formula})"


def declarations(names, sort):
    return [f"(declare-const {name} {sort})" for name in names]


def export(path, destination):
    data = json.loads(path.read_text())
    r, s = data["counts"]
    n = r + s - 2
    zero = (0,) * n
    axes = [tuple(int(j == i) for j in range(n)) for i in range(n)]
    F, G = [zero, *axes[: r - 1]], [zero, *axes[r - 1 :]]
    P, Q = [f"a{i}" for i in range(r)], [f"b{j}" for j in range(s)]
    pairs = {(i, j): add(f, g) for i, f in enumerate(F) for j, g in enumerate(G)}
    T = {(i, j): f"t{i}_{j}" for i, j in pairs}
    start = ["(set-logic QF_LRA)"]
    geometry = start + declarations((f"x{i}" for i in range(n)), "Real")
    for support in (F, G):
        for lower, upper in zip(support, support[1:]):
            geometry.append(assertion(f"(< {coordinate(lower)} {coordinate(upper)})"))
    order = "<" if r == s else "distinct"
    geometry.append(assertion(f"({order} {coordinate(F[-1])} {coordinate(G[-1])})"))

    masses = start + declarations(P + Q + list(T.values()), "Real")
    for v in P + Q:
        masses.append(assertion(f"(< 0 {v} 1)"))
    for i, j in ((0, 0), (r - 1, s - 1)):
        masses.append(assertion(f"(= (+ {P[i]} {Q[j]}) 1)"))
        masses.append(assertion(f"(<= (* 4 {T[i, j]}) 1)"))
    masses.append(assertion(f"(<= {P[0]} {P[-1]})"))
    masses.append(assertion(f"(= (- {T[0, s - 1]} {T[r - 1, 0]}) (- {P[0]} {P[-1]}))"))
    for (i, j), t in T.items():
        for upper in (P[i], Q[j]):
            masses.append(assertion(f"(< {t} {upper})"))
        masses.append(assertion(f"(> {t} 0)"))
        masses.append(assertion(f"(> (+ 1 {t}) (+ {P[i]} {Q[j]}))"))
    # Multiplication by the same positive mass preserves order and equality.
    for (i, j), t in T.items():
        for (k, l), u in T.items():
            if i == k and j < l:
                a, b = Q[j], Q[l]
            elif j == l and i < k:
                a, b = P[i], P[k]
            else:
                continue
            for op in ("=", "<"):
                masses.append(assertion(f"(= ({op} {a} {b}) ({op} {t} {u}))"))

    # Only a new fractional-fractional equality can add a term on specialization.
    # An additional equality of candidate unit positions only identifies Booleans
    # or sets them to false, both allowed when representing the actual assignment.
    for index, node in enumerate(data["nodes"]):
        flat = [tuple(row) for row in node["flat"]]
        rows = [tuple(z) for z in node["rows"]]
        if any(len(v) != n or any(type(c) is not int for c in v) for v in flat + rows):
            raise ValueError("invalid coordinate vector")
        restricted = restriction(flat)
        generic = [f"(= {coordinate(basis)} 0)" for basis in flat]
        extra = {
            subtract(z, pair)
            for z in rows
            for pair in pairs.values()
            if restricted(z) != restricted(pair)
        }
        generic.extend(f"(distinct {coordinate(v)} 0)" for v in sorted(extra))
        geometry.append(assertion(f"(not {combine('and', generic, 'true')})"))

        shift = subtract(F[-1], G[-1])
        forbidden_a = set(map(restricted, F + G + [add(shift, g) for g in G]))
        forbidden_b = set(map(restricted, F + G + [subtract(f, shift) for f in F]))
        bits = {}
        masses.append("(push 1)")

        def unit_term(die, position, weight, forbidden):
            position = restricted(position)
            if position in forbidden:
                return []
            key = (die, position)
            if key not in bits:
                bits[key] = f"u{index}_{len(bits)}"
                masses.extend(declarations([bits[key]], "Bool"))
            return [f"(ite {bits[key]} {weight} 0)"]

        for z in rows:
            terms = [T[ij] for ij, loc in pairs.items() if restricted(loc) == restricted(z)]
            for g, b in zip(G, Q):
                terms.extend(unit_term("A", subtract(z, g), b, forbidden_a))
            for f, a in zip(F, P):
                terms.extend(unit_term("B", subtract(z, f), a, forbidden_b))
            total = combine("+", terms, "0")
            masses.append(assertion(f"(let ((sum {total})) (or (= sum 0) (= sum 1)))"))
        masses.extend(("(check-sat)", "(get-proof)", "(pop 1)"))
    geometry.extend(("(check-sat)", "(get-proof)"))
    destination.mkdir(parents=True, exist_ok=True)
    for kind, lines in (("geometry", geometry), ("mass", masses)):
        (destination / f"{path.stem}-{kind}.smt2").write_text("\n".join(lines) + "\n")
    return len(data["nodes"])
