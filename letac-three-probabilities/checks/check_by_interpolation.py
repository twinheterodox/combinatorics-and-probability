"""Second check, using only integer arithmetic. No imports of the first checker.
The equations in the two unknown weights are solved by determinants. Numerators
for the last two rows are reconstructed from integer samples, with the
determinant left in (including at a zero of the determinant).
"""
from math import gcd, factorial
from itertools import product
from collections import Counter

def primitive(p):
    p=list(p)
    while p and p[-1]==0:p.pop()
    if not p:return ()
    g=gcd(*p)*(1 if p[-1]>0 else -1)
    return tuple(x//g for x in p)

def remainder(p,q):
    while len(p)>=len(q):
        k=len(p)-len(q)
        p=primitive([q[-1]*v-(0 if j<k else p[-1]*q[j-k]) for j,v in enumerate(p)])
    return p

def common(p,q):
    p,q=primitive(p),primitive(q)
    while q:
        p,q=q,remainder(p,q)
    assert p
    return p

def interpolate(vals):
    # Newton interpolation at 0,1,...,6. Two additional samples check the degree.
    p=[0]*7
    term=[1]
    for j in range(7):
        assert vals[0]%factorial(j)==0
        for i,c in enumerate(term):
            p[i]+=c*(vals[0]//factorial(j))
        term=[a-j*b for a,b in zip([0]+term,term+[0])]
        vals=[b-a for a,b in zip(vals,vals[1:])]
    assert not any(vals)
    return primitive(p)

def test():
    counts=Counter()
    # State 0 is an absent weight, 1 is a or b, and 2 is u or v.
    # L and R are indexed by the multiple (0 through 5).
    leaf=set()
    for slots in product(range(3),repeat=7):
        L=(0,1,2)+slots[:3]
        R=(0,1)+slots[3:]
        if 2 not in R[2:4]:continue
        if R[2]==2 and R[3]==L[3]:continue
        rows=[]
        for a in range(9):
            def equation(n,u,v,d):
                va=(0,a*d,u)
                vb=(0,(1-a)*d,v)
                return (va[L[n]]+vb[R[n]]-d)*d+sum(va[L[i]]*vb[R[n-i]] for i in range(1,n))
            mat=[]
            for n in (2,3):
                z=equation(n,0,0,1)
                mat.append((equation(n,1,0,1)-z,equation(n,0,1,1)-z,-z))
            (l,m,r),(h,k,s)=mat
            d=l*k-h*m
            u,v=r*k-s*m,l*s-h*r
            assert equation(2,u,v,d)==equation(3,u,v,d)==0
            rows.append([d,equation(4,u,v,d),equation(5,u,v,d)])
        det,p,q=[interpolate(column) for column in zip(*rows)]
        assert 1<=len(det)<=2
        g=common(p,q)
        counts[len(g)-1]+=1
        # Remove extraneous rational roots. The residual degree is all that
        # matters for degree >= 4. Remove the known quadratic factors too.
        for div in [(-i,1) for i in range(-6,7)]+[(-1,2)]+[(i,j,1) for i in range(-2,3) for j in range(-4,3)]:
            while len(g)>=len(div) and not remainder(g,div):
                h=list(g);res=[0]*(len(g)-len(div)+1)
                for i in reversed(range(len(res))):
                    assert h[i+len(div)-1]%div[-1]==0
                    res[i]=h[i+len(div)-1]//div[-1]
                    for k,c in enumerate(div):h[i+k]-=res[i]*c
                assert not any(h)
                g=primitive(res)
        if len(g)>1:
            assert len(g)==4
            d,c,b,a=g
            disc=b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
            assert disc>0
            leaf.add((g,disc))
    assert sum(counts.values())==972
    print("Second check, by interpolation. Pairs:",sum(counts.values()))
    print("GCD degrees before removing common factors:",sorted(counts.items()))
    print("Remaining factors (constant first) and discriminants:",sorted(leaf))

if __name__=='__main__':
    assert __debug__
    test()
