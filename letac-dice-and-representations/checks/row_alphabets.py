#!/usr/bin/env python3
"""Enumerate normalized cubic alphabets with a fixed bound on row length.

A row is a fiber of the map (i,j) -> i+j. Its entries are products of the
two label weights. Arithmetic and comparisons in the cubic field are exact.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from fractions import Fraction as Q
import json
from pathlib import Path
import sympy as sp

z=sp.Symbol("z")
def trim(p):
    p=list(p)
    while len(p)>1 and not p[-1]:
        p.pop()
    return tuple(p)
ONE=(1,)
X=(0,1)
B=(1,-1)

def add(p,q):
    return trim([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0)
                 for i in range(max(len(p),len(q)))])
def neg(p):
    return tuple(-x for x in p)
def mul_x(p):
    return trim((0,)+p)
def sub_from_one(items):
    p=ONE
    for q in items:
        p=add(p,neg(q))
    return p

def table(values):
    return list(values[1:])+[mul_x(v) for v in values]

def possible_next(values,R):
    entries=table(values)
    polys=set()
    for k in range(1,R):
        for terms in combinations_with_replacement(entries,k):
            p=sub_from_one(terms)
            if p not in (ONE,(0,)) and p not in values:
                polys.add(p)
    return sorted(polys)

@lru_cache(maxsize=None)
def cubic_factors(p):
    if len(p)<4:return ()
    P=sp.Poly.from_list(list(reversed(p)),gens=z)
    ans=[]
    for f,e in P.factor_list()[1]:
        if f.degree()!=3 or abs(f.LC())!=1: continue
        f=f.monic()
        if f.discriminant()>=0 or f.eval(0)>=0 or f.eval(1)<=0:continue
        ans.append(tuple(int(i) for i in reversed(f.all_coeffs())))
    return tuple(ans)

def reduce_poly(p,m):
    p=list(p)
    while len(p)>3:
        w=p.pop()
        for j in range(3):
            p[len(p)-3+j]-=w*m[j]
    return trim(p)

def evaluate(p,x):
    value=0
    for c in reversed(p):
        value=value*x+c
    return value

@lru_cache(maxsize=None)
def root_sign(p,m):
    if p==(0,):return 0
    l,h=Q(0),Q(1)
    while True:
        low=sum(v*(l if v>=0 else h)**i for i,v in enumerate(p))
        high=sum(v*(h if v>=0 else l)**i for i,v in enumerate(p))
        if low>0:return 1
        if high<0:return -1
        mid=(l+h)/2
        if evaluate(m,mid)>0:h=mid
        else:l=mid

def search(R):
    count=Counter()
    survivors={}
    seen=set()
    shapes=[inds for k in range(1,R+1)
            for inds in combinations_with_replacement(range(7),k)]
    for c in possible_next([ONE,B],R):
        for d in possible_next([ONE,B,c],R):
            count['ordered_symbolic_alphabets']+=1
            entries=table([ONE,B,c,d])
            equations=[sub_from_one(entries[i] for i in ix) for ix in shapes]
            polys={m for eq in equations for m in cubic_factors(eq)}
            for m in polys:
                C,D=(reduce_poly(i,m) for i in (c,d))
                vals=(B,C,D)
                if len(set(vals))!=3 or not all(root_sign(v,m)>0 and root_sign(add(ONE,neg(v)),m)>0 for v in vals):continue
                # Sorted key ignores the order of first appearances of the two
                # later values. Keep a fixed indexing for the row table.
                key=(m,*sorted([C,D]))
                if key in seen:continue
                seen.add(key);count['physical_cubic_alphabets']+=1
                C,D=key[1:]
                entries=table([ONE,B,C,D])
                rows=[ix for ix in shapes if reduce_poly(sub_from_one(entries[i] for i in ix),m)==(0,)]
                covered={i for ix in rows for i in ix}
                if len(covered)<7:continue
                count['cover_all_cell_types']+=1
                # At 2f the quadratic coefficient in the power basis is +1.
                quadratic=[i for i,v in enumerate((B,C,D)) if len(v)==3 and v[2]==1]
                early=[i for i in range(3) if len((B,C,D)[i])<3]
                early.append(3) # fractional A times unit B
                if not any(4 in ix and any(j in ix and
                        all(k in early for k in listremove(ix,j,4)) for j in quadratic) for ix in rows):continue
                count['initial_quadratic_row']+=1
                survivors[key]=rows
    return dict(count),[{"minimal":m,"c":c,"d":d,"rows":rows} for (m,c,d),rows in sorted(survivors.items())]

def listremove(row,*values):
    rest=list(row)
    for v in values:
        rest.remove(v)
    return rest

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('R',type=int,default=3,nargs='?')
    parser.add_argument('--out',type=Path)
    args=parser.parse_args()
    counts,survivors=search(args.R)
    out={"max_representations":args.R,"counts":counts,"survivors":survivors}
    if args.out:args.out.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(counts))
