"""Check the exceptional twelve rows and exact interval estimates in the intervening-pair corollary."""
from fractions import Fraction as Q
from itertools import product
import sympy as s

x=s.Symbol('x')
y=1-x
survivors=[]
for k in [0,1]:
    u=1-x*y-k*y
    for m,n in product(range(3),range(2)):
        p=s.Poly(u*y+k*x*y+(0,x,u)[m]+n*y-1,x)
        assert not p.is_zero
        for h,_ in p.factor_list()[1]:
            if h.degree()>=3 and h.count_roots(0,1):
                survivors.append((k,m,n,h.monic().as_expr()))
assert survivors==[(0,0,1,x**3-2*x**2+3*x-1)]
print("Rows without the second die's last class through 3f. One cubic in (0,1) among 12 cases:",survivors)
lo,hi=Q(43,100),Q(44,100)
p=lambda z:z**3-2*z**2+3*z-1
assert p(lo)<0<p(hi)
ul,uh=Q(75,100),Q(76,100)
assert hi<Q(1,2) and ul<1-hi*(1-hi)<1-lo*(1-lo)<uh
assert 0<ul-(1-lo) and uh-(1-hi)<lo
assert 0<1-2*hi<1-2*lo<lo
assert 0<1-hi-hi*uh<1-lo-lo*ul<lo
vl,vh=ul-hi,uh-lo
assert Q(3,10)<vl
assert 0<1-hi-hi*(1-lo)-hi*vh<1-lo-lo*(1-hi)-lo*vl<Q(1,4)
print('Exact interval checks passed.')
