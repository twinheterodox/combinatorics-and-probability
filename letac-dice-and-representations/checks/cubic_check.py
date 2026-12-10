"""Independent cubic-factor enumeration using the rational root theorem only."""

import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))  # Sibling modules are also needed under python -I.
from full_rows import all_rows, evaluate, lower_bound


UNIT = (1,)
X = (0,1)
B = (1,-1)


def trim(values):
    p = list(values)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)


def complement(terms):
    values = [1] + [0] * 4
    for term in terms:
        for i, c in enumerate(term):
            values[i] -= c
    return trim(values)


def cells(fractions):
    return [*fractions, X, *((0,)+v for v in fractions)]


def next_coefficients(fractions):
    products = cells(fractions)
    vals = {complement(row) for n in (1,2) for row in combinations_with_replacement(products,n)}
    return vals.difference([UNIT,(0,),*fractions])


def divisors(a):
    a = abs(a)
    return {j for i in range(1,isqrt(a)+1) if a % i == 0 for j in (i,a//i)}


def rational_roots(p):
    if not p[0]:
        return {Fraction(0)} | rational_roots(p[1:]) if len(p)>1 else set()
    return {r for u in divisors(p[0]) for v in divisors(p[-1]) for s in (-1,1)
            if evaluate(p,(r:=Fraction(s*u,v))) == 0}


def divide_linear(p, r):
    reverse = [p[-1]]
    for v in reversed(p[1:-1]):
        reverse.append(v + r*reverse[-1])
    assert p[0] + r*reverse[-1] == 0
    return tuple(reversed(reverse))


@lru_cache(None)
def cubics(p):
    if len(p) < 4:
        return ()
    p = tuple(x//gcd(*p) for x in p)
    candidates = [p] if len(p)==4 else [divide_linear(p,r) for r in rational_roots(p)]
    valid = set()
    for v in candidates:
        normalized = tuple(Fraction(c,v[-1]) for c in v)
        if any(c.denominator != 1 for c in normalized):
            continue
        m = tuple(map(int,normalized))
        C,B1,A,_ = m
        discriminant = A*A*B1*B1-4*B1**3-4*A**3*C-27*C*C+18*A*B1*C
        if C<0<sum(m) and discriminant<0 and not rational_roots(m):
            valid.add(m)
    return valid


def reduce_mod(v,m):
    v = list(v)
    while len(v)>3:
        high = v.pop()
        for j in range(3):
            v[len(v)-3+j] -= high*m[j]
    return trim(v)


def sign(p,m):
    if not any(p):
        return 0
    if lower_bound(p,m)>0:
        return 1
    assert lower_bound(tuple(-c for c in p),m)>0
    return -1


def enumerate_palettes():
    physical = set()
    symbolic = 0
    for c in next_coefficients([B]):
        for d in next_coefficients([B,c]):
            symbolic += 1
            products = cells([B,c,d])
            for n in (1,2,3):
                for row in combinations_with_replacement(products,n):
                    for m in cubics(complement(row)):
                        cd = sorted(reduce_mod(v,m) for v in (c,d))
                        if len(set([B,*cd]))<3:
                            continue
                        if all(sign(v,m)>0 and sign(complement([v]),m)>0 for v in cd):
                            physical.add((m,*cd))
    return symbolic,physical


def initial_row_possible(row,c,d):
    if 5 not in row:
        return False
    for j,v in enumerate((B,c,d),1):
        if len(v)!=3 or v[2]!=1 or j not in row:
            continue
        rest = list(row)
        rest.remove(5)
        rest.remove(j)
        earlier = {4} | {k for k,w in enumerate((B,c,d),1) if len(w)<3}
        if set(rest) <= earlier:
            return True
    return False


if __name__ == "__main__":
    symbolic,physical = enumerate_palettes()
    actual = {}
    hist = Counter()
    for m,c,d in sorted(physical):
        rows = all_rows(m,c,d)
        short = {r for r in rows if len(r)<=3}
        if {k for r in short for k in r} != set(range(8)):
            continue
        hist["covered"] += 1
        if any(initial_row_possible(r,c,d) for r in short):
            actual[m,c,d] = short
    published = json.loads((ROOT/"three-representations.json").read_text())["survivors"]
    expected = {(tuple(r["minimal"]),tuple(r["c"]),tuple(r["d"])):
                {(0,),*(tuple(j+1 for j in row) for row in r["rows"])} for r in published}
    assert (symbolic,len(physical),hist["covered"],len(actual)) == (106,159,75,66)
    assert actual == expected
    print("Ordered symbolic, physical, covered, early row:",symbolic,len(physical),
          hist["covered"],len(actual))
    print("Every retained palette and short row matches.")
