"""Finite tests of the end-gap proof. No full example is assumed to exist."""
from check import get, counts, norm, reflected, Q, prefixes
from itertools import product

assert __debug__

def div_u(c,u):
    w=[]
    for i,v in enumerate(c):
        w.append(v-sum(w[i-j] for j in u[1:] if j<=i))
    return w

def shape(r,inner):
    u=[0,r]
    for gap in inner:
        u.append(u[-1]+gap)
    u.append(u[-1]+r)
    return u

def early():
    # Generate all local nonnegative binary-product prefixes on a selection
    # of symmetric shapes. Use artificial norm coefficients to test D.
    for r in range(2,9):
        for a in (Q(1,5),Q(3,7)):
            for t in range(1,r):
                for g in range(r,2*r+1):
                    u=shape(r,[g])
                    for b,c in prefixes(u,t,a,2*r+t-1):
                        T=div_u(c,u)
                        assert set(T)<={0,1}
                        for i,z in enumerate(T):
                            if z:
                                assert b[i]==1-a*get(b,i-t)>Q(1,2)
                            elif i<r+t:
                                assert not b[i]
                        counts['end gap actual prefixes']+=1
                        for k in (4,5,8):
                            e=[1]*k+[2,-3,1]
                            D=div_u(reflected(c,norm(u,t,e)),u)
                            for i in range(min(k*t,len(D))):
                                assert D[i]>=0
                                s=u[-1]-t
                                assert D[i]==T[i]-get(T,i-t)+get(T,i-t-r)+get(T,i-s)
                                counts['initial quotient comparisons']+=1

def counts_test(u,t,h):
    # Only necessary local constraints. Determine which terms could change
    # in each direction. Permit all changes which survive the separate tests.
    r=u[1]; m=u[-1]; n=(h+1)*t+r; delta=m-2*t; x=n-m+t
    indices=[h*t+r-w for w in u]
    # Z positive entails D at x-u equal to 1. If the corresponding
    # D positions would force a collision at a total below 2r+t, reject.
    plus=[x-w for w in u[2:] if x>=w]
    if len(plus)>=h-2:
        counts['end gap positive candidates before collisions']+=1
        if x<2*r+t:  # J_x forced 1 by any such change
            assert len(plus)<h-1
        else:
            assert len(plus)==h-2
            rows=[i+w for i in plus for w in u if i+w<min(2*r+t,n-r)]
            assert len(set(rows))<len(rows)
    # Z negative below kt and with D controlled entails T at index i
    # positive. All such T in the large-weight range compete for one total.
    possible=[j for j,i in enumerate(indices) if i>=0]
    if h*t-delta<2*r+t:
        possible.remove(1) # J_kt forced 1
        heavy_already=h*t<2*r+t
    else:
        heavy_already=False
    heavy=[j for j in possible if indices[j]<min(h*t,2*r+t)]
    if len(possible)-len(heavy)+min(len(heavy),int(not heavy_already))<h-1:
        return
    counts['end gap negative candidates before collisions']+=1
    assert len(possible)==h-1
    forced=[i for i in indices if 0<=i<h*t and i-delta<2*r+t]
    rows=[i+w for i in forced for w in u if i+w<h*t and i+w-delta<2*r+t]
    assert len(set(rows))<len(rows)

def gaps():
    for r in range(2,17):
        for n in range(1,14): # number of gaps between first and last gaps
            for pattern in product([r,r+1,2*r],repeat=min(3,(n+1)//2)):
                u=shape(r,[pattern[min(j,n-1-j)%len(pattern)] for j in range(n)])
                for t in range(1,r):
                    for h in range(3,17):
                        counts_test(u,t,h)
                        counts['end gap sign-count configurations']+=1

if __name__=='__main__':
    early()
    gaps()
    for name,v in sorted(counts.items()):print(f'{name} = {v}')
