"""Second local computation for the four-representation theorem. No optimization. Run with assertions enabled.

Reconstruct polynomials from their values at 0,...,6. Recover the two weights by
solving rational linear systems. Test signs by the field norm, generate rows by
combinations, and evaluate difference scores as quadratic forms directly.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product,combinations
from math import lcm
from pathlib import Path
import json
import sympy as sp

X=sp.Symbol('X')
basis=[sp.Poly(sp.binomial(X,i).expand(func=True),X,domain=sp.QQ) for i in range(7)]
@lru_cache(None)
def interpolate(v):
    p=0*basis[0]
    for b in basis:
        p+=v[0]*b
        v=tuple(j-i for i,j in zip(v,v[1:]))
    return p

@lru_cache(None)
def extras(cap,alphabet):
    return [z for h in range(cap+1) for z in combinations_with_replacement(alphabet,h)
            if 'a' not in z or 'b' not in z]

def total(word,**cells):
    return sum(cells[x] for x in word)

def equations():
    # Each yields numerator U,V, denominator D and one polynomial H to be zero.
    for h in range(3):
        for s in extras(3,'abuv'):
            d=s.count('u')-s.count('v')
            if not d:continue
            for t in extras(2,'abuvw'):
                def eq(a,b,w):
                    C=1-h*a
                    u=1-w-total(s,a=a,b=b,u=0,v=C)
                    v=d*C-u
                    H=total(t,a=d*a,b=d*b,w=d*w,u=u,v=v)+u*b+a*v-d
                    return u,v,d,H
                yield 1,eq
    for s in extras(1,'ab'):
        for t in extras(2,'abuvw'):
            for r in extras(3,'abuvwlg'):
                def eq(a,b,w):
                    C=1-w-total(s,a=a,b=b)
                    def res(u):
                        v=C-u
                        return 1-u*b-a*v-total(t,a=a,b=b,u=u,v=v,w=w)
                    u=res(0)
                    d=res(0)-res(1)
                    v=C*d-u
                    H=total(r,a=d*a,b=d*b,u=u,v=v,w=d*w,l=u*b,g=a*v)*d+u*v-d*d
                    return u,v,d,H
                yield 2,eq
    for s in extras(2,'ab'):
        for t in extras(3,'abuw'):
            if t.count('w')==t.count('u'):continue
            for r in extras(3,'abuvw'):
                def eq(a,b,w):
                    u=1-w-total(s,a=a,b=b)
                    v=1-total(t,a=a,b=b,u=u,w=w)
                    return u,v,1,u*b+total(r,a=a,b=b,u=u,v=v,w=w)-1
                yield 3,eq
    for c in (0,1):
        for t in extras(3-c,'abu'):
            if t.count('u')>1:continue
            if len(t)+c<=2:
                for r in extras(3-c-len(t),'abuv'):
                    def eq(a,b,w):
                        u=1-w-c*b
                        v=1-u*b-c*w-total(t,a=a,b=b,u=u)
                        H=a*v+c*u*b+total(t,a=w,b=w,u=u*b)+total(r,a=a,b=b,u=u,v=v)-1
                        return u,v,1,H
                    yield 4,eq
            for r in extras(3,'abuwl'):
                def eq(a,b,w):
                    u=1-w-c*b
                    v=1-total(r,a=a,b=b,u=u,w=w,l=u*b)
                    return u,v,1,u*b+c*w+total(t,a=a,b=b,u=u)-1
                yield 5,eq

@lru_cache(None)
def factors(v):
    p=interpolate(v)
    assert not p.is_zero
    fs=[]
    for poly,e in p.factor_list()[1]:
        m=poly.monic()
        if m.degree()==3 and m.discriminant()<0 and abs(poly.LC())==1 and m.eval(0)<0<m.eval(1):
            fs.append(m)
    return fs

@lru_cache(None)
def weights(m,d,v):
    y=interpolate(v).rem(m)
    den=interpolate(d)
    matrix=sp.Matrix(3,3,lambda i,j:(den*basis[1]**j).rem(m).nth(i))
    x=matrix.inv()*sp.Matrix([y.nth(j) for j in range(3)])
    if x[2]==0:return
    p=sp.Poly(x[0]+x[1]*X+x[2]*X**2,X,domain=sp.QQ)
    if m.resultant(p)>0 and m.resultant(1-p)>0:
        return tuple(Q(z) for z in x)

def rebuild():
    jobs={}
    for tag,fn in equations():
        U,V,d,H=zip(*(fn(x,1-x,x*(1-x)) for x in range(7)))
        for m in factors(H):
            u=weights(m,d,U)
            if not u:continue
            v=weights(m,d,V)
            if not v:continue
            n=lcm(*(z.denominator for z in u+v))
            key=((-int(m.nth(2)),int(m.nth(1)),-int(m.nth(0))),n,
                 tuple(int(z*n) for z in u),tuple(int(z*n) for z in v))
            jobs.setdefault(key,set()).add(tag)
    return jobs

def make_rows(key):
    (T,L,N),n,u,v=key
    m=sp.Poly(X**3-T*X**2+L*X-N,X)
    U,V=[sum(c*X**j for j,c in enumerate(z)) for z in (u,v)]
    cells=[sp.Poly(c,X).rem(m) for c in
           (n*n*X,n*n*(1-X),U*n,V*n,n*n*X*(1-X),n*U*(1-X),n*X*V,U*V)]
    data=[tuple(int(p.nth(i)) for i in range(3)) for p in cells]+[(0,0,0)]
    out=[]
    for row in combinations_with_replacement(range(9),4):
        if tuple(sum(data[k][i] for k in row) for i in range(3))==(n*n,0,0):
            out.append(tuple(row.count(j) for j in range(8)))
    return sorted(out)

def crossed(key,rs,steps):
    # Direct quadratic evaluation, including the exact increments.
    cells=[(i,j) for i in range(3) for j in range(3)]
    def from_sum(row):
        a,b,u,v,w,l,g,z=row
        return (0,b,v,a,w,g,u,l,z)
    for h,vec in steps:
        assert all(type(q)==int for q in vec) and 1<=h<=2
        coeff=dict(zip(combinations_with_replacement(cells,2),vec[9:]))
        def pair(i,j,minus):
            (x,y),(z,t)=cells[i],cells[j]
            return tuple(sorted(((x,t),(z,y)))) if minus else (cells[i],cells[j])
        def score(counts,minus):
            return sum(vec[i]*n for i,n in enumerate(counts))+sum(
              coeff[pair(i,j,minus)]*(counts[i]*(counts[i]-1)//2 if i==j else counts[i]*counts[j])
              for i,j in combinations_with_replacement(range(9),2))
        pos=[(1,0,0,0,0,0,0,0,0)]+list(map(from_sum,rs))
        assert min(score(c,False) for c in pos)>=0
        allowed={pair(i,j,False) for c in pos for i,j in combinations_with_replacement(range(9),2)
                 if c[i] and c[j]>(i==j)}
        for c in product(*[range(1+h if pair(i,i,True) in allowed else 2) for i in range(9)]):
            if any(c[i] and c[j] and pair(i,j,True) not in allowed for i,j in combinations(range(9),2)):
                continue
            base=score(c,True)
            assert base<=0
            active=[i for i in range(9) if c[i]==h and pair(i,i,True) in allowed]
            for i in active:
                t=list(c)
                t[i]+=1
                assert score(t,True)<=base
            assert all(coeff[pair(i,j,True)]<=0 for i,j in combinations_with_replacement(active,2))
        if vec[0]>0:return []
        rs=[r for r in rs if not score(from_sum(r),False)]
    return rs

def ruled_out(rows,tags):
    """A weaker selection of necessary prefix tests. Use only after all exclusions."""
    if not all(map(any,zip(*rows))):
        return True
    low=[r for r in rows if r[5:]==(0,0,0)]
    if 2 in tags or 4 in tags:
        return False    # no special tests for these cases
    if 1 in tags and any(r[5:]==(1,1,0) for r in rows):
        # Compare P with Q, or with the union Q+S.
        for B in [0,1]:
            if any(k+B*g>1 for _,_,_,_,k,_,g,_ in rows):
                continue
            if any(i!=j+B*y for i,j,r,y,k,_,_,_ in low if k==0):
                continue
            if not any(k==1 and r!=y and i<=1 and j+B*y<=1 for i,j,r,y,k,_,_,_ in low):
                break
        else:
            return False
    if 3 in tags:
        at_two=any(r[4]>=2 or r[:5] in [(0,0,1,0,1),(0,1,1,0,1)] for r in low)
        if at_two:
            # Map (r,k) at q to required l at q+f.
            allowed={(0,2):1,(1,2):2,(0,1):0,(1,0):1,(2,1):2}
            need={allowed.get((r[2],r[4])) for r in low if r[3]==1}
            if any(r[5] in need and r[6:]==(1,0) for r in rows):
                return False
    if 5 in tags:
        for c in [0,1]:
            for r in rows:
                if r[3:]==(0,c,1,0,0) and any(t[4:]==(r[0]+r[1],r[2]+c,0,0) for t in rows):
                    return False
    return True

def main():
    from candidates import candidates,rows
    jobs=rebuild()
    assert jobs==candidates(4)
    print("Rebuilt all tables and timing cases by interpolation and norms",len(jobs))
    cert=json.loads(Path(__file__).with_name("certificates.json").read_text())
    used=set()
    for key,tags in jobs.items():
        rs=make_rows(key)
        assert rs==rows(key,4)
        name=json.dumps(key,separators=(',',':'))
        if name in cert:
            used.add(name)
            rs=crossed(key,rs,cert[name])
        assert ruled_out(rs,tags)
    assert used==set(cert)
    print("All excluded with a separate, weaker selection of prefix tests")
    print("All row lists agree. Direct quadratic certificate replays",len(used))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    main()
