"""Finite consistency checks for One lighter label in Letac's dice problem. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

assert __debug__, "Run without -O"
counts=Counter()

def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return c

def mul_all(seq):
    a=[1]
    for b in seq:
        a=multiply(a,b)
    return a

def projection_tests():
    # Polynomial identities can be checked with distinct rational nodes.
    # Interpolate the B evaluations independently of the q-basis expansion.
    for m in range(4,10):
        for digits in product(range(3),repeat=m-1):
            if 2 not in digits: continue
            t=1+digits.index(2)
            s=1+digits[::-1].index(2)
            if t>=s: continue
            U=[1]+[int(x==1) for x in digits]+[1]
            W=[0]+[(i%3+1)*int(x==2) for i,x in enumerate(digits)]+[0]
            d=2+(sum(digits)%4)
            a=[-2,1,3,-4,6][:d]
            A=[[u+v*w for u,w in zip(U,W)] for v in a]
            H=[1,-1,0,2,1]
            N=mul_all(A)
            C=multiply(H,N)
            J=multiply(H,N[::-1])
            assert sum(J)==sum(C) and sum(x*x for x in J)==sum(x*x for x in C)
            bs=[mul_all(A[:i]+A[i+1:]+[H]) for i in range(d)]
            # Coefficient of y^(d-1) in the reduction of y^(d-1) B(y)
            # modulo prod(y+a_i), by Lagrange interpolation at y=-a_i.
            weights=[Q((-v)**(d-1),prod(w-v for w in a if w!=v)) for v in a]
            P=[sum(q*f[j] for q,f in zip(weights,bs)) for j in range(len(bs[0]))]
            assert P==mul_all([U]*(d-1)+[H])
            first=next((i for i in range(s) if U[i]!=U[m-i]),s)
            UP=multiply(P,U)
            assert J[:first]==UP[:first]
            if first<s:
                assert J[first]==UP[first]+d*(U[m-first]-U[first])
                counts['projection cases with mismatch']+=1
            counts['projection cases']+=1

def symmetric_shapes(m):
    for mask in range(1<<(m//2)):
        half=[i for i in range(1,m//2+1) if (mask>>(i-1))&1]
        if half:
            yield sorted({0,m,*half,*[m-i for i in half]})

def chains():
    # Construct the matrix directly by the saturated row rule.
    # Check the anti-diagonal reflection, then compare every equal shift.
    for m in range(2,25):
        for u in symmetric_shapes(m):
            p=len(u)-1
            values={0:Q(4,7)}
            consistent=True
            for i,x in enumerate(u):
                for j,y in enumerate(u):
                    if x==y:continue
                    val=Q(3,7) if i==j+1 else Q(0)
                    assert x-y==u[p-j]-u[p-i]
                    if val!=values.setdefault(x-y,val):consistent=False
            adj={x-y for x,y in zip(u[1:],u[:-1])}
            distant={x-y for j,x in enumerate(u) for y in u[:max(0,j-1)]}
            assert consistent==(not adj&distant)
            counts['symmetric unit sets']+=1
            if not consistent: counts['unit sets violating gap rule']+=1

def get(a,i):
    return a[i] if 0<=i<len(a) else 0

def prefixes(u,t,a,n):
    # Actual nonnegative triangular division with both binary choices on a
    # previously empty total. Only enforce the equations to degree n.
    b=[Q(1)]; c=[1]
    def descend():
        i=len(b)
        if i>n:
            yield b,c
            return
        w=a*get(b,i-t)+sum(b[i-j] for j in u[1:] if j<=i)
        if w>1: return
        for bit in ((1,) if w else (0,1)):
            b.append(bit-w); c.append(bit)
            yield from descend()
            c.pop(); b.pop()
    yield from descend()

def norm(u,t,e):
    m=u[-1]
    U=[int(i in u) for i in range(m+1)]
    p=[1]
    for i,x in enumerate(e[1:],1):
        p=multiply(U,p)
        p[i*t]+=x
    return p

def reflected(c,N):
    # Solve N H = C by integer triangular division, then reverse the
    # actual coefficients of N. No expansion of 1/G is used here.
    h=[]
    for i,x in enumerate(c):
        h.append(x-sum(N[j]*h[i-j] for j in range(1,min(i+1,len(N)))))
    return multiply(N[::-1][:len(c)],h)[:len(c)]

def prefixes_test():
    for m in range(4,14):
        for u in symmetric_shapes(m):
            r=u[1]; gaps=[x-y for x,y in zip(u[1:],u)]
            for t in range(1,(m+1)//2):
                if t in u:continue
                s=m-t
                for a in (Q(2,7),Q(5,7)):
                    for b,c in prefixes(u,t,a,m+t):
                        assert all(b[t+x-y]==(a if i==j+1 else 0)
                                   for i,x in enumerate(u) for j,y in enumerate(u[:i]))
                        assert min(gaps)==r
                        counts['actual chain prefixes']+=1
                    for k in (2,3,4):
                        n=k*t+r
                        if n>16:continue
                        # Generic test polynomial G, a controls only the local
                        # division. No claim that G(-1/a)=0 or that N divides C.
                        N=norm(u,t,[1]+[0]*(k-1)+[1,-3,2,1])
                        N2=norm(u,t,[1,1,2,-2,3]) if k==2 else None
                        for b,c in prefixes(u,t,a,n):
                            if b[k*t]==0:continue
                            J=reflected(c,N)
                            assert J[n]==k+get(c,r-k*(s-t))
                            counts['trace zero comparisons']+=1
                            if k==2:
                                J=reflected(c,N2)
                                assert J[2*t]==get(b,2*t-s)-1
                                if get(b,2*t-s)==1:
                                    assert J[n]==2+2*get(c,r-2*(s-t))
                                    counts['exceptional second coefficient']+=1
                                counts['second coefficient comparisons']+=1

if __name__=='__main__':
    projection_tests(); chains(); prefixes_test()
    for k,v in sorted(counts.items()):print(f'{k} = {v}')
