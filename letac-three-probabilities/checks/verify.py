#!/usr/bin/env python3
"""Check a finite reduction and integer crossing inequalities for at most four representations.

Python 3.10+ and SymPy suffice. Optional --generate also needs SciPy and NumPy.
All paths are local to this bundle.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from math import gcd,lcm
from fractions import Fraction
import json
import sys
from candidates import candidates,rows
from prefix import viable

BOUND = 4
PATH = Path(__file__).resolve().with_name('certificates.json')
# Class cells are numbered in row-major order, including cell 0 for a unit pair.
ORDER = [3,1,6,2,4,7,5,8]           # a,b,u,v,ab,ub,av,uv
PAIRS = list(combinations_with_replacement(range(9),2))
DIM = 9+len(PAIRS)

def cross(i,j):
    a,b=divmod(i,3)
    c,d=divmod(j,3)
    return tuple(sorted((3*a+d,3*c+b)))

def feature(row,minus):
    count=Counter(row)
    pairs=Counter(cross(i,j) if minus else (i,j) for i,j in combinations(sorted(row),2))
    return tuple(count[i] for i in range(9))+tuple(pairs[p] for p in PAIRS)

def models(rows,threshold):
    plus=[feature([0],False)]
    for row in rows:
        plus.append(feature([i for i,n in zip(ORDER,row) for _ in range(n)],False))
    allowed={p for j,p in enumerate(PAIRS) if any(v[9+j] for v in plus)}
    minus=set()
    for size in range(1,10):
        for support in combinations(range(9),size):
            if any(cross(i,j) not in allowed for i,j in combinations(support,2)):
                continue
            repeats=[i for i in support if (i,i) in allowed]
            for nums in product(range(1,threshold+1),repeat=len(repeats)):
                row=list(support)
                for i,n in zip(repeats,nums):
                    row.extend([i]*(n-1))
                base=feature(row,True)
                minus.add(base)
                active=[i for i,n in zip(repeats,nums) if n==threshold]
                for i in active:
                    once=feature(row+[i],True)
                    minus.add(tuple(v-w for v,w in zip(once,base)))
                for i,j in combinations_with_replacement(active,2):
                    coordinate=9+PAIRS.index(cross(i,j))
                    minus.add(tuple(int(k==coordinate) for k in range(DIM)))
    return plus,sorted(minus)

def dot(x,y):
    return sum(c*d for c,d in zip(x,y))

def find(rows):
    import numpy as np
    from scipy.optimize import linprog
    for threshold in range(1,4):
        plus,minus=models(rows,threshold)
        rules=np.array([tuple(-x for x in v) for v in plus]+minus)
        S=np.sum(plus,axis=0)
        result=linprog(np.ones(DIM*2),A_ub=np.hstack([rules,-rules]),
                       b_ub=np.zeros(len(rules)),A_eq=np.r_[S,-S][None,:],b_eq=[1],
                       bounds=(0,None),method='highs')
        if not result.success:
            continue
        coords=[Fraction(float(h)).limit_denominator(1000000)
                for h in result.x[:DIM]-result.x[DIM:]]
        scale=lcm(*(c.denominator for c in coords))
        ints=[int(c*scale) for c in coords]
        return [threshold,[c//gcd(*ints) for c in ints]]
    raise ValueError("No separating inequality found")

def check(rows,step):
    threshold,y=step
    assert type(threshold) is int and 1<=threshold<=3
    assert len(y)==DIM and all(type(c) is int for c in y)
    plus,minus=models(rows,threshold)
    scores=[dot(y,v) for v in plus]
    assert min(scores)>=0 and max(scores)>0
    assert all(dot(y,v)<=0 for v in minus)
    return [] if scores[0]>0 else [r for r,s in zip(rows,scores[1:]) if s==0]

def main(generate):
    assert __debug__
    proof={} if generate else json.loads(PATH.read_text())
    jobs=candidates(BOUND)
    print("Distinct normalized cubic tables",len(jobs))
    stats=Counter()
    needed=set()
    for vals,tags in sorted(jobs.items()):
        active=rows(vals,BOUND)
        if not all(map(any,zip(*active))):
            stats['missing cell']+=1
            continue
        if not set(viable(active,tags)):
            stats['initial rows impossible']+=1
            continue
        stats['using crossing']+=1
        key=json.dumps(vals,separators=(',',':'))
        needed.add(key)
        if generate:
            proof[key]=[]
        n=0
        while set(viable(active,tags)):
            if generate:
                try: proof[key].append(find(active))
                except ValueError:
                    print("Unresolved",vals,tags,active)
                    raise
            step=proof[key][n]
            active=check(active,step)
            stats['inequalities']+=1
            stats['threshold '+str(step[0])]+=1
            n+=1
        stats['tables needing '+str(n)+' inequalities']+=1
        assert n==len(proof[key])
    assert set(proof)==needed
    if generate:
        PATH.write_text(json.dumps(proof,sort_keys=True,separators=(',',':')).replace(']],"',']],\n"')+'\n')
    for label,total in sorted(stats.items()):
        print(label,total)
    print("All tables excluded by exact arithmetic.")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert sys.argv[1:] in ([],['--generate'])
    main(bool(sys.argv[1:]))
