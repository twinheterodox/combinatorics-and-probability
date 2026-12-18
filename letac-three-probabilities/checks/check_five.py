"""Exact polynomial test for the five initial multiples. Uses SymPy over QQ."""
from collections import Counter
from itertools import product
import sympy as s
x,U=s.symbols("x U")
y=1-x

def starts():
    # Both extra weights first appear at 2f.
    V=1-x*y-U
    for r,t in product(range(3),repeat=2):
        if r==t:  # 0 + 0, x + y, U + V are all excluded.
            continue
        eq=s.expand(x*V+y*U+(0,x,U)[r]+(0,y,V)[t]-1)
        assert s.degree(eq,U)==1
        u=s.cancel(-eq.subs(U,0)/eq.coeff(U))
        v=s.cancel(V.subs(U,u))
        yield '22', [x,u,(0,x,u)[r]], [y,v,(0,y,v)[t]],u,v
    # The extra weights first appear at 2f and 3f respectively.
    for k in (0,1):
        u=s.expand(1-x*y-k*y)
        for r in (0,x,u):
            v=s.expand(1-r-u*y-k*x*y)
            yield '23',[x,u,r],[y,k*y,v],u,v

def row(A,B):
    assert len(A)==len(B)
    return sum(a*b for a,b in zip(A,reversed(B)))-1

def poly(p):
    return s.Poly(s.together(p).as_numer_denom()[0],x,domain=s.QQ)

def check():
    counts=Counter()
    factors=set()
    for kind,A,B,u,v in starts():
        assert s.cancel(row(A[:1],B[:1])+A[1]+B[1])==0
        assert s.cancel(row(A[:2],B[:2])+A[2]+B[2])==0
        alpha=(0,x,u)
        beta=(0,y,v)
        # All denominators are nonzero at any irrational x.
        for z in alpha+beta:
            assert s.degree(s.cancel(z).as_numer_denom()[1],x)<=1
        fourth=row(A,B)
        for a4,b4 in product(alpha,beta):
            p=poly(fourth+a4+b4)
            fifth=row(A+[a4],B+[b4])
            for a5,b5 in product(alpha,beta):
                q=poly(fifth+a5+b5)
                g=p.gcd(q)
                assert not g.is_zero
                counts[kind]+=1
                for h,_ in g.factor_list()[1]:
                    factors.add(h.monic())
    print("Number of pairs of equations by first occurrences:",dict(counts))
    print("Distinct irreducible factors of the common divisors:",len(factors))
    print("Degrees:",dict(sorted(Counter(p.degree() for p in factors).items())))
    for p in sorted(factors,key=lambda p:str(p.as_expr())):
        if p.degree()>=3:print(p.as_expr())
    return factors

if __name__=="__main__":
    assert __debug__
    factors=check()
    assert max(p.degree() for p in factors)<=3
    assert {p.as_expr() for p in factors if p.degree()==3}=={x**3+x**2-5*x-1,x**3-4*x**2+4}
    assert all(p.discriminant()==592 for p in factors if p.degree()==3)
