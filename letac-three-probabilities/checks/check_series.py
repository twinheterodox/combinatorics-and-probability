"""Exact stress tests for the power series and the last block of interference."""
from itertools import product
from random import Random
from collections import Counter

def mul(x,y,n):
    out=[0]*n
    for i,v in enumerate(x[:n]):
        if v:
            for j,t in enumerate(y[:n-i]):
                out[i+j]+=v*t
    return out

def power(x,r,n):
    y=[1]+[0]*(n-1)
    for j in range(r):
        y=mul(y,x,n)
    return y

def test():
    # Exhaust the possible single digits in the induction in Lemma 6, with
    # overlap of the previous unit labels already excluded.
    count=0
    for j in range(3):
        for F in product(range(2),repeat=j+1):
            if sum(F)>1:continue
            for H in product(range(2),repeat=j+1):
                for h in (0,1):
                    d=h-sum(a*b for a,b in zip(F,H))
                    if d%2==0:
                        assert d==0
                        count+=1
    print('Binary induction cases with integer deviation:',count)
    # Test a whole block at once. Build the quotient powers directly,
    # with many intervening nonmultiples allowed in the fourth block.
    rng=Random(1712)
    counts=Counter()
    for r in (2,3):
        for f in range(2,19):
            n=4*f
            for _ in range(40):
                L=[0]*n
                L[0]=1
                L[2*f]=rng.randint(-4,4)
                L[3*f:]=[rng.randint(-3,3) for _ in range(f)]
                D=[rng.randrange(2) for _ in range(n)]
                D[0]=1
                k=rng.randrange(1,f)
                for i in range(k,n,f): D[i]=0
                vals=[]
                for h in (1,r):
                    # First quotient divided by x^f, second by x^(rf).
                    J=power(L,h,n)
                    for step in range(1,4):
                        M=power(L,h+step,n)
                        c=rng.randint(-8,8)
                        for i in range(step*f,n):J[i]+=c*M[i-step*f]
                    vals.append(mul(D,J,n)[3*f+k])
                assert vals[1]==r*vals[0]
                counts[r]+=1
                counts['nonzero']+=bool(vals[0])
    print('Last block identity:',dict(counts))

if __name__=='__main__':
    assert __debug__
    test()
