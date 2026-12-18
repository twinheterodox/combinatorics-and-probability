"""Necessary initial rows for each of the five orders of first occurrence."""
from itertools import product

def viable(rows,tags):
    if not all(map(any,zip(*rows))):
        return
    early = [row for row in rows if not any(row[5:])]   # no ub, av, uv
    plain = [row for row in early if not row[4]]        # no ab either
    def mixed(l,g,z=0,k=None):
        return any(row[5:]==(l,g,z) and (k is None or k==row[4]) for row in rows)

    # A and B say whether to join the last class to the first lighter class.
    grouped = [(A,B) for A,B in product(range(2),repeat=2)
               if all(i+A*r==j+B*y for i,j,r,y,*_ in plain)
               if all(k+A*l+B*g+A*B*z<=1 for *_,k,l,g,z in rows)]
    at_two = [(i,j,r,y) for i,j,r,y,k,*_ in early if k==1]
    if 1 in tags and mixed(1,1) and any(j==0 and r==y==1 for i,j,r,y,*_ in plain):
        for i,j,r,y in at_two:
            if r!=y and all(max(i+A*r,j+B*y)<=1 for A,B in grouped):
                yield 1
    if 2 in tags and mixed(1,1) and any(r==y==1 for i,j,r,y in at_two):
        if any(row[-1]==1 for row in rows):
            yield 2
    if not mixed(1,0):
        return
    for i,j,r,y in at_two:
        if (r,y)!=(1,0):
            continue
        if 3 in tags and ((i==0 and j<=1) or any(row[4]>=2 for row in early)):
            for _,_,R,Y,K,*_ in early:
                if Y!=1:
                    continue
                for d,D,h in [(1,0,0),(1,0,1),(0,1,0),(0,0,1),(0,1,2)]:
                    if (K,R)==(D+2*d,h) and mixed(R+d,1):
                        yield 3
        if i or j>1:
            continue
        c=j
        for I,J,R,Y,K,L,G,Z in rows:
            if (L,G,Z,K)!=(1,0,0,c) or R>1:
                continue
            if 4 in tags and Y==1 and mixed(c+R,1,k=I+J):
                yield 4
            if 5 in tags and Y==0 and mixed(c+R,0,k=I+J):
                yield 5
