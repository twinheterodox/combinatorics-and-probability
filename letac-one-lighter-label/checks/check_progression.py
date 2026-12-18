"""Check the two readings of E and the endpoint calculation with exact integers."""
from check import norm,reflected,get,counts
from itertools import product
import random
assert __debug__

def test():
    rng=random.Random(1629)
    for p in range(2,9):
        for r in range(1,10):
            m=p*r
            u=list(range(0,m+1,r))
            for t in range(1,(m+1)//2):
                if t in u:continue
                if r%t==0:continue # impossible since c_0 would have to vanish
                s=m-t; D=s-t
                for k in [4,5,6,7,9]:
                    n=k*t; M=n+r
                    # Synthetic prefixes impose only the coefficients of C
                    # used in the E comparison. The constructed J need not
                    # be binary. Test the identities even when it is not.
                    for f in (-2,-1,1,2):
                        c=[rng.randrange(2) for _ in range(M+1)]
                        for h in range(k+1):
                            c[h*t]=c[h*t+r]=1
                        for h in range(r-t,0,-t): c[h]=0
                        e=[1]*k+[1-f,rng.randrange(-2,3),1]
                        j=reflected(c,norm(u,t,e))
                        z=[x-y for x,y in zip(j,c)]
                        def E(v):
                            return sum(get(z,v-x) for x in u)-get(j,v-s)+get(c,v-t)
                        assert E(n)==f
                        assert E(M)==f*(2-k-get(j,r-k*D))
                        assert E(M)-E(n)==j[M]-1-get(z,n-m)-get(j,M-s)+get(j,n-s)
                        counts['progression difference identities']+=1
                        if r>=k*D:counts['reverse term in range']+=1
                        if k==4:
                            w=n-m
                            # Both quotient indices are less than m+r.
                            def vu(i):return get(c,i)-get(c,i-r)
                            assert get(j,w)==get(c,w)-vu(w-t)+vu(w-s)
                            counts['fourth-order linear comparisons']+=1

def bound():
    # Grant all endpoint bits independent freedom, including the two
    # forming Z_{kt-m}. No model of the rest of either die is needed.
    for jr,jm,cm,jrs,js,jearly in product(range(2),repeat=6):
        rhs=jr-1-(jm-cm)-jrs+js
        for k in range(4,11):
            for f in [-3,-2,-1,1,2,3]:
                counts['binary endpoint cases']+=1
                if f*(1-k-jearly)!=rhs:continue
                counts['endpoint equalities before unit test']+=1
                assert (k,f,jr,jm,cm,jrs,js,jearly)==(4,1,0,1,0,1,0,0)
                for v,vr,vy,X in product(range(2),repeat=4):
                    if jm!=cm-vy+v:continue
                    if v+vr>1:continue
                    assert X+v-vr>0  # contradicts the summed inequality
    assert counts['endpoint equalities before unit test']==1

if __name__=='__main__':
    test();bound()
    for k,v in sorted(counts.items()):print(f'{k} = {v}')
