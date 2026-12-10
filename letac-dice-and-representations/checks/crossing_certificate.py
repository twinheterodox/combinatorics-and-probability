#!/usr/bin/env python3
"""Generate or verify separating inequalities for the three-representation case.

Verification uses only Python integers and the standard library. Each vector
records eight single cell counts, then 36 unordered distinct-representation
pair counts. Cell index 4*i+j names A class i and B class j.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json
from math import gcd, lcm
from pathlib import Path

HERE=Path(__file__).resolve().parent
PAIRS=list(combinations_with_replacement(range(8),2))
NFEAT=8+len(PAIRS)
SPECIAL=((-1,2,-1,1),(0,1,-1),(1,-1,1))


def key(a):
    return tuple(tuple(a[v]) for v in ('minimal','c','d'))


def swap(cell,other):
    i,j=divmod(cell,4)
    k,l=divmod(other,4)
    return tuple(sorted((4*i+l,4*k+j)))


def feature(row,difference):
    counts=Counter(row)
    pairs=Counter(swap(i,j) if difference else (i,j)
                  for i,j in combinations(sorted(row),2))
    return tuple(counts[i] for i in range(8))+tuple(pairs[p] for p in PAIRS)


def models(a,cap):
    # Input numbering omitted the isolated unit-by-unit row.
    plus_rows=[(0,)]+[tuple(i+1 for i in row) for row in a['rows']]
    plus=[feature(row,False) for row in plus_rows]
    valid={p for j,p in enumerate(PAIRS) if any(v[8+j] for v in plus)}
    minus=set()
    for size in range(1,9):
        for support in combinations(range(8),size):
            if any(swap(i,j) not in valid for i,j in combinations(support,2)):
                continue
            loops=[i for i in support if (i,i) in valid]
            for multiplicities in product(range(1,cap+1),repeat=len(loops)):
                row=list(support)
                for i,n in zip(loops,multiplicities):
                    row.extend([i]*(n-1))
                base=feature(row,True)
                minus.add(base)
                unbounded=[i for i,n in zip(loops,multiplicities) if n==cap]
                for i in unbounded:
                    once=feature(row+[i],True)
                    minus.add(tuple(v-w for v,w in zip(once,base)))
                for i,j in combinations_with_replacement(unbounded,2):
                    coordinate=8+PAIRS.index(swap(i,j))
                    minus.add(tuple(int(k==coordinate) for k in range(NFEAT)))
    return plus,sorted(minus)


def requirements(v,special):
    # The sum at the first fractional position contains cells 1 and 4.
    req=list(v[:8])+[v[8+PAIRS.index((1,4))]]
    if special:
        req.append(v[1]-v[5]) # (u-f) g > 0 from the multiplier inequality
    return req


def dot(a,b):
    return sum(u*v for u,v in zip(a,b))


def certify(y,w,plus,minus,special):
    assert len(y)==NFEAT and len(w)==9+int(special)
    assert all(isinstance(h,int) for h in y+w)
    assert min(w)>=0 and sum(w)>0
    assert all(dot(y,p)>=dot(w,requirements(p,special)) for p in plus)
    assert all(dot(y,m)<=0 for m in minus)


def find_separator(plus,minus,special):
    import numpy as np
    from scipy.optimize import linprog
    # Use an optimizer only to locate a rational separating inequality.
    # The subsequent integer checks are conclusive.
    nreq=9+int(special)
    feature_rows=np.array(plus+[tuple(-h for h in m) for m in minus])
    rewards=np.array([requirements(p,special) for p in plus]+[[0]*nreq for _ in minus])
    rules=np.hstack([-feature_rows,feature_rows,rewards])
    normal=np.r_[np.zeros(2*NFEAT),np.ones(nreq)]
    result=linprog(np.r_[np.ones(2*NFEAT),np.zeros(nreq)],A_ub=rules,
                   b_ub=np.zeros(len(rules)),A_eq=normal[None,:],b_eq=[1],
                   bounds=(0,None),method='highs')
    if not result.success:
        return None
    reals=np.r_[result.x[:NFEAT]-result.x[NFEAT:2*NFEAT],result.x[2*NFEAT:]]
    rationals=[Fraction(float(x)).limit_denominator(100000) for x in reals]
    scale=lcm(*(x.denominator for x in rationals))
    vals=[int(x*scale) for x in rationals]
    divisor=gcd(*vals)
    vals=[v//divisor for v in vals]
    y,w=vals[:NFEAT],vals[NFEAT:]
    certify(y,w,plus,minus,special)
    return y,w


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--generate',action='store_true')
    args=parser.parse_args()
    data=json.loads((HERE/'three-representations.json').read_text())['survivors']
    path=HERE/'crossing-duals.json'
    if args.generate:
        rows=[]
        for a in data:
            special=key(a)==SPECIAL
            for cap in (1,2):
                plus,minus=models(a,cap)
                cert=find_separator(plus,minus,special)
                if cert is not None:break
            if cert is None:raise AssertionError(key(a))
            y,w=cert
            rows.append({'key':key(a),'cap':cap,'y':y,'w':w})
        path.write_text(json.dumps(rows,separators=(',',':'))+'\n')
    certs=json.loads(path.read_text())
    assert len(data)==len(certs)==66
    for a,cert in zip(data,certs):
        assert key(a)==tuple(map(tuple,cert['key']))
        plus,minus=models(a,cert['cap'])
        certify(cert['y'],cert['w'],plus,minus,key(a)==SPECIAL)
    print('Verified',len(certs),'integer separation certificates;',dict(Counter(c['cap'] for c in certs)),
          'by truncation threshold. The multiplicities themselves are unbounded.')
