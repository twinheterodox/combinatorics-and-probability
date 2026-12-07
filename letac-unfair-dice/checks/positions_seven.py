"""Construct the position and weight statements for splits (3,4) and (2,5)."""

import json
from collections import defaultdict
from itertools import combinations

from positions_six import (
    add,
    assertion,
    combine,
    coordinate,
    declarations,
    restriction,
    subtract,
)


def mass_axioms(p, q, products, contraction):
    yield from (f"(< 0 {v} 1)" for v in p + q)
    for i, j in ((0, 0), (len(p) - 1, len(q) - 1)):
        yield f"(= (+ {p[i]} {q[j]}) 1)"
        yield f"(<= (* 4 {products[i, j]}) 1)"
    yield f"(<= {p[0]} {p[-1]})"
    yield f"(= (- {products[0, len(q) - 1]} {products[len(p) - 1, 0]}) (- {p[0]} {p[-1]}))"
    for (i, j), h in products.items():
        yield f"(< 0 {h} {p[i]})"
        yield f"(< {h} {q[j]})"
        yield f"(< (+ {p[i]} {q[j]}) (+ 1 {h}))"
    # In one row or column the same positive factor multiplies both weights.
    # Comparing the remainders also works, using the complementary factor.
    for (i, j), (k, l) in combinations(products, 2):
        if i == k:
            v, w = q[j], q[l]
        elif j == l:
            v, w = p[i], p[k]
        else:
            continue
        h, t = products[i, j], products[k, l]
        for op in ("<", "="):
            yield f"(= ({op} {v} {w}) ({op} {h} {t}))"
            if contraction:
                yield f"(= ({op} {v} {w}) ({op} (- {v} {h}) (- {w} {t})))"


def mass_region(index, f, g, rows, p, q, products):
    pair_terms = defaultdict(list)
    for (i, j), h in products.items():
        pair_terms[add(f[i], g[j])].append(h)
    difference = subtract(f[-1], g[-1])
    forbidden = [
        set(f + g) | {add(difference, y) for y in g},
        set(f + g) | {subtract(x, difference) for x in f},
    ]
    bits = [{}, {}]
    yield "(push 1)"
    for z in rows:
        terms = list(pair_terms.get(z, ()))
        for side, (positions, weights) in enumerate(((g, q), (f, p))):
            for loc, weight in zip(positions, weights, strict=True):
                u = subtract(z, loc)
                if u in forbidden[side]:
                    continue
                mapping = bits[side]
                if u not in mapping:
                    name = f"u{index}_{side}_{len(mapping)}"
                    mapping[u] = name
                    yield from declarations([name], "Bool")
                terms.append(f"(ite {mapping[u]} {weight} 0)")
        total = combine("+", terms, "0")
        yield assertion(f"(let ((sum {total})) (or (= sum 0) (= sum 1)))")

    # Only sites occurring at a fractional-pair sum are primary. A unit-unit
    # pair exhausts its row, so every fractional contribution there is absent.
    primary = []
    witnesses = defaultdict(set)
    for mapping, positions in zip(bits, (g, f), strict=True):
        candidates = {subtract(z, x) for z in pair_terms for x in positions}
        available = {u: name for u, name in mapping.items() if u in candidates}
        primary.append(available)
        for u, name in available.items():
            for x in positions:
                witnesses[add(u, x)].add(name)
    for u, a in primary[0].items():
        for v, b in primary[1].items():
            z = add(u, v)
            if z in pair_terms:
                yield assertion(f"(not (and {a} {b}))")
            else:
                for w in sorted(witnesses.get(z, ())):
                    yield assertion(f"(not (and {a} {b} {w}))")
    yield "(check-sat)"
    yield "(get-proof)"
    yield "(pop 1)"


def export(cover, destination):
    data = json.loads(cover.read_bytes())
    r, s = data["counts"]
    if (r, s) not in ((3, 4), (2, 5)) or data["unit_conflicts"] is not True:
        raise ValueError("expected a seven-label cover with unit exclusions")
    if type(data["contraction"]) is not bool:
        raise ValueError("invalid contraction flag")
    n = r + s - 2
    axes = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    zero = (0,) * n
    F, G = [zero, *axes[: r - 1]], [zero, *axes[r - 1 :]]
    pairs = {add(x, y) for x in F for y in G}
    p, q = [f"a{i}" for i in range(r)], [f"b{j}" for j in range(s)]
    products = {(i, j): f"t{i}_{j}" for i in range(r) for j in range(s)}
    geometry = ["(set-logic QF_LRA)", *declarations((f"x{i}" for i in range(n)), "Real")]
    for positions in F, G:
        for lower, upper in zip(positions, positions[1:]):
            geometry.append(assertion(f"(< {coordinate(lower)} {coordinate(upper)})"))
    geometry.append(assertion(f"(distinct {coordinate(F[-1])} {coordinate(G[-1])})"))
    masses = ["(set-logic QF_LRA)", *declarations(p + q + list(products.values()), "Real")]
    masses.extend(map(assertion, mass_axioms(p, q, products, data["contraction"])))
    for index, node in enumerate(data["nodes"]):
        flat = list(map(tuple, node["flat"]))
        rows = list(map(tuple, node["rows"]))
        if node["result"] != "unsat" or not rows:
            raise ValueError(f"open or empty region {index}")
        if any(len(v) != n or any(type(c) is not int for c in v) for v in flat + rows):
            raise ValueError(f"invalid position vector at region {index}")
        reduce = restriction(flat)
        generic = [f"(= {coordinate(x)} 0)" for x in flat]
        extra = {subtract(z, h) for z in rows for h in pairs if reduce(z) != reduce(h)}
        generic.extend(f"(distinct {coordinate(x)} 0)" for x in sorted(extra))
        geometry.append(assertion(f"(not {combine('and', generic, 'true')})"))
        masses.extend(
            mass_region(
                index, list(map(reduce, F)), list(map(reduce, G)), map(reduce, rows), p, q, products
            )
        )
    geometry.extend(("(check-sat)", "(get-proof)"))
    destination.mkdir(parents=True, exist_ok=True)
    for label, lines in (("geometry", geometry), ("mass", masses)):
        (destination / f"{cover.stem}-{label}.smt2").write_text("\n".join(lines) + "\n")
    return len(data["nodes"])
