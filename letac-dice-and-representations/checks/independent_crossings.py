#!/usr/bin/env python3
"""Reconstruct the weight tables and verify the crossing certificates with SymPy.

Run python3 checks/independent_crossings.py from the project root.
The verifier reads the four JSON data files and imports no companion programs.
"""
import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import prod
from pathlib import Path

import sympy as sp

T = sp.Symbol('T')
P = lambda *a: sp.Poly.from_list(list(reversed(a)), T, domain=sp.ZZ)
unit, var = P(1), P(0, 1)
zero, b = P(0), unit - var


def coordinates(p):
    return tuple(map(int, reversed(p.all_coeffs())))


def cells(top):
    return tuple(top) + tuple(var * v for v in top)


def weighted_multisets(values, k):
    return {sum(items, zero) for items in multisets(values, k)}


def extend(top):
    usable = cells(top)[1:]
    possible = {unit - total for k in (1, 2) for total in weighted_multisets(usable, k)}
    return [top + (v,) for v in possible.difference(top, {zero})]


@cache
def admissible_roots(poly):
    """Irreducible monic algebraic-integer factors with a nonreal embedding."""
    if poly.degree() < 3:
        return ()
    found = []
    for factor, _ in poly.factor_list()[1]:
        deg = factor.degree()
        if deg < 3 or abs(factor.LC()) != 1:
            continue
        for interval in physical_intervals(factor):
            found.append((factor, interval))
    return tuple(found)


@cache
def physical_intervals(factor):
    roots = [tuple(Fraction(v) for v in ab) for ab, _ in
             factor.intervals(eps=sp.Rational(1, 2**55))]
    if len(roots) == factor.degree():
        return ()
    inside = []
    for lo, hi in roots:
        assert hi < 0 or lo > 1 or 0 < lo < hi < 1
        if 0 < lo < hi < 1:
            inside.append((lo,hi))
    return tuple(inside)


def bounds(v, interval):
    lo, hi = interval
    low = sum(c * (lo if c > 0 else hi)**k for k,c in enumerate(v))
    high = sum(c * (hi if c > 0 else lo)**k for k,c in enumerate(v))
    return low, high


def candidate_tables(top):
    candidates = set()
    weights = cells(top)[1:]
    for k in range(1,4):
        for total in weighted_multisets(weights, k):
            candidates.update(admissible_roots(unit - total))
    physical = set()
    for factor, interval in candidates:
        values = tuple(coordinates(v.rem(factor)) for v in top)
        if len(set(values)) != len(values) or (0,) in values:
            continue
        good = True
        for v in values[1:]:
            lo,hi = bounds(v, interval)
            if hi <= 0 or lo >= 1:
                good = False
                break
            assert 0 < lo <= hi < 1
        if good:
            physical.add((coordinates(factor), interval, *sorted(values[2:])))
    return physical


def short_rows(weights, m):
    return {indices for k in (1,2,3) for indices in multisets(range(len(weights)),k)
            if (sum((weights[i] for i in indices),zero) - unit).rem(m).is_zero}


def initial(rows, weights, size):
    """Exactly one endpoint of power-basis degree 2 and the forced (f,f) cell."""
    early = {i for i in range(1,size) if weights[i].degree() <= 1} | {size}
    for i in range(2,size):
        if weights[i].degree() != 2 or weights[i].nth(2) != 1:
            continue
        for row in rows:
            rest = list(row)
            if i in rest and size+1 in rest:
                rest.remove(i)
                rest.remove(size+1)
                if all(j in early for j in rest):
                    return True
    return False


def group_vectors(indices, columns, costs):
    """Enumerate one half of counts and hash by exact field sum; keep multiplicities."""
    scale = 1 << 28
    by_value = defaultdict(list)
    n = len(columns[0])
    def visit(k, budget, partial, labels):
        if k == len(indices):
            by_value[partial].append(labels)
            return
        i = indices[k]
        cost = costs[i]
        for count in range(budget // cost + 1):
            visit(k+1, budget-count*cost,
                  tuple(x + count*y for x,y in zip(partial,columns[i])),
                  labels + (i,)*count)
    visit(0, scale, (0,)*n, ())
    return by_value


def unrestricted_rows(weights, interval, degree):
    """Meet in the middle on exact additive coordinates, with dyadic cost bounds."""
    columns = [coordinates(v)+(0,)*(degree-len(coordinates(v))) for v in weights]
    scale = 1 << 28
    costs = [int(bounds(v,interval)[0] * scale) for v in columns]
    assert min(costs) > 0
    ids = set(range(1,len(weights)))
    def complexity(group):
        return prod(scale//costs[i]+1 for i in group)
    split = min(combinations(sorted(ids), len(ids)//2),
                key=lambda g: max(complexity(g), complexity(ids-set(g))))
    left = group_vectors(split, columns, costs)
    right = group_vectors(sorted(ids-set(split)), columns, costs)
    target = columns[0]
    rows = {(0,)}
    for v, lhs in left.items():
        rhs = right.get(tuple(x-y for x,y in zip(target,v)), ())
        rows.update(tuple(sorted(a+c)) for a in lhs for c in rhs)
    return rows


SPECIAL = ((-1,2,-1,1),(0,1,-1),(1,-1,1))

def check_separator(key, rows, cert):
    # Smallest allowed support counts 0,1,2. At 2 the variable can grow
    # without bound exactly for a type admitting a double. Sample the quadratic
    # on the adjacent lattice to obtain the coefficients in the Newton basis.
    width = len(key)+1
    count = 2*width
    pairs = tuple(multisets(range(count),2))
    def crossed(i,j):
        return tuple(sorted((i-i%width+j%width, j-j%width+i%width)))
    y, w = cert['y'], cert['w']
    assert len(y)==count+len(pairs) and len(w)==count+1+int(key==SPECIAL)
    assert all(type(x) is int for x in y+w) and min(w)>=0 and any(w)
    pair_price = dict(zip(pairs,y[count:]))
    compatible = set()
    for row in rows:
        singles = [row.count(i) for i in range(count)]
        doublets = list(combinations(row,2))
        compatible.update(doublets)
        req = singles + [doublets.count((1,width))]
        if key == SPECIAL:
            req += [singles[1]-singles[5]]
        actual = sum(y[i] for i in row) + sum(pair_price[p] for p in doublets)
        assert actual >= sum(x*v for x,v in zip(req,w))
    def value(row):
        return sum(y[i] for i in row) + sum(pair_price[crossed(i,j)]
                                             for i,j in combinations(row,2))
    # Recursively grow every compatible support, allowing repeated typed
    # representatives only when their crossing occurs on the sum side.
    counts = Counter()
    def visit(i, row, free):
        if i < count:
            visit(i+1, row, free)
            if all(crossed(i,j) in compatible for j in row):
                visit(i+1, row+(i,), free)
                if (i,i) in compatible:
                    visit(i+1, row+(i,i), free+(i,))
            return
        if not row:
            return
        base = value(row)
        assert base<=0
        counts['regions'] += 1
        first = {j:value(row+(j,)) for j in free}
        assert all(v<=base for v in first.values())
        for j,k in multisets(free,2):
            assert value(row+(j,k))-first[j]-first[k]+base<=0
        counts['unbounded regions'] += bool(free)
    visit(0, (), ())
    return counts


def check_examples():
    def representations(support):
        return Counter(i+j for i,j in multisets(sorted(support),2))
    first = representations(set(range(5)) | {20,21} | set(range(80,87)))
    assert first[41]==first[42]==1
    # Every unequal-weight pair includes a label whose double is repeated.
    classes = [{0,10,13,15,40},{11},{12},{14}]
    rolls = representations(set.union(*classes))
    assert all(rolls[2*i] >= 2 for cls in classes[1:] for i in cls)
    assert sorted(min(a)+min(b) for a,b in multisets(classes,2)) == [
        0,11,12,14,22,23,24,25,26,28]


def make_map(path):
    data = json.loads(path.read_text())
    table = {tuple(map(tuple,x['key'])):x for x in data}
    assert len(table)==len(data)
    return table


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checks', type=Path, nargs='?', default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Please run without -O: verification uses assertions.')
    check_examples()
    reference = json.loads((args.checks/'three-representations.json').read_text())
    short_expected = {(tuple(r['minimal']),tuple(r['c']),tuple(r['d'])):
                      {(0,)} | {tuple(i+1 for i in row) for row in r['rows']}
                      for r in reference['survivors']}
    short_certs = make_map(args.checks/'crossing-duals.json')
    all_certs = make_map(args.checks/'unrestricted-duals.json')
    extra_certs = make_map(Path(__file__).with_name('additional-crossings.json'))
    formal3 = extend((unit,b))
    formal4 = [d for c in formal3 for d in extend(c)]
    print('Symbolic three-/four-value lists:', len(formal3),len(formal4), flush=True)
    assert len(formal4)==106
    physical = set()
    for shape in formal4:
        physical.update(candidate_tables(shape))
    three_value = set().union(*(candidate_tables(shape) for shape in formal3))
    extra_keys = set()
    extra_embeddings = Counter()
    extra_regions = Counter()
    found_short, used_all = set(), set()
    short_stats, all_stats, proof_stats, lengths, extra_stats = (Counter() for _ in range(5))
    for minimal,interval,*tail in sorted(physical | three_value):
        key = (minimal,*tail)
        m = P(*minimal)
        top = (unit,b,*(P(*v) for v in tail))
        weights = tuple(v.rem(m) for v in cells(top))
        rows = short_rows(weights,m)
        covered = {i for row in rows for i in row}==set(range(len(weights)))
        early = covered and initial(rows,weights,len(top))
        if len(top)!=4 or m.degree()!=3:
            extra_stats[m.degree(),len(top),'physical']+=1
            extra_stats[m.degree(),len(top),'coverage']+=covered
            extra_stats[m.degree(),len(top),'2f']+=early
            if early:
                extra_embeddings[key] += 1
                if key not in extra_keys:
                    extra_regions.update(check_separator(key,rows,extra_certs[key]))
                extra_keys.add(key)
            continue
        short_stats['physical']+=1
        short_stats['covered']+=covered
        short_stats['2f']+=early
        if early:
            assert short_expected[key]==rows
            proof_stats.update(check_separator(key,rows,short_certs[key]))
            found_short.add(key)
        allrows = unrestricted_rows(weights,interval,3)
        assert rows=={row for row in allrows if len(row)<=3}
        if early:
            lengths[max(map(len,allrows))]+=1
        if {i for row in allrows for i in row} != set(range(8)):
            all_stats['missing type']+=1
        elif not initial(allrows,weights,4):
            all_stats['missing 2f']+=1
        elif key in all_certs:
            proof_stats.update(check_separator(key,allrows,all_certs[key]))
            all_stats['certified']+=1
            used_all.add(key)
        else:
            all_stats['undecided']+=1
        if key==((-2,2,2,1),(-1,2,1),(0,0,1)):
            worked={(0,), (1,4), (1,3,5), (2,3,7), (2,5,6)}
            assert rows==worked
    assert found_short==set(short_certs)==set(short_expected) and used_all==set(all_certs)
    assert short_stats=={'physical':159,'covered':75,'2f':66}
    assert all_stats=={'missing type':33,'missing 2f':10,'certified':80,'undecided':36}
    print('Four-value cubic case:',dict(short_stats))
    print('Unrestricted sums:',dict(all_stats))
    print('Maximal lengths on the 66:',dict(sorted(lengths.items())))
    print('Integer region checks:',dict(proof_stats))
    assert extra_keys==set(extra_certs)
    assert Counter(len(key[0])-1 for key in extra_keys)=={3:9,4:74}
    shared_quartic = ((1,-3,1,1,1),(0,0,1),(1,0,-1,-1))
    assert {key:n for key,n in extra_embeddings.items() if n>1} == {shared_quartic:2}
    assert extra_stats=={(d,n,test):v for (d,n,v) in ((3,3,9),(4,4,75))
                          for test in ('physical','coverage','2f')}
    print('Additional cubic cases (three positive values): 9')
    print('Additional quartic cases (four positive values): 75 real tables, 74 distinct keys')
    print('Additional exact crossing certificates:',len(extra_keys),dict(extra_regions))


if __name__=='__main__':
    main()
