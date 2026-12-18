"""Exact local tests. The random examples test algebra, without the sign hypotheses."""
from check import norm,reflected,counts,get,Q
import random
assert __debug__

def xm(b,e):
    # multiply a power basis vector by a in the specified quotient ring
    return [(b[k-1] if k else 0)-b[-1]*(-1)**(len(b)-k)*e[len(b)-k] for k in range(len(b))]

def division(c,u,t,e):
    # Direct B=C/A division with coefficients in the power basis at a.
    d=len(e)-1
    b=[]; coords=[]; S=[]
    # Recover the q-coordinates by triangular back substitution.
    def recover(w):
        tmp=w[:]; out=[0]*d
        for i in range(d-1,-1,-1):
            z=tmp[i]*(-1)**i
            out[i]=z
            for j in range(i+1):tmp[j]-=z*(-1)**j*e[i-j]
        assert not any(tmp)
        return out
    for i,bit in enumerate(c):
        v=[bit]+[0]*(d-1)
        for j in u[1:]:
            if j<=i:v=[x-y for x,y in zip(v,b[i-j])]
        if t<=i:v=[x-y for x,y in zip(v,xm(b[i-t],e))]
        b.append(v)
        coords.append(recover(v))
        S.append(recover(xm(v,e))[0])
    return list(map(list,zip(*coords))),S

def compare():
    rng=random.Random(257)
    for trial in range(1200):
        m=rng.randrange(4,24)
        t=rng.randrange(1,(m+1)//2)
        s=m-t; D=s-t
        w={0,m}
        for j in range(1,m//2+1):
            if j!=t and rng.randrange(3)==1:w.update([j,m-j])
        u=sorted(w)
        e=[1,1,1,rng.randrange(-3,5),rng.randrange(-4,5),1]
        for h in [t,s]:
            c=[1]+[rng.randrange(2) for i in range(m+2*t+1)]
            N=norm(u,h,e)
            J=reflected(c,N)
            P,S=division(c+[0]*max(0,5*D-s) if h==s else c,u,h,e)
            p,l=P[:2]
            for i in range(len(c)):
                j=c[i]-get(S,i-h)+sum(e[k]*get(P[k-1],i-h-k*(m-2*h)) for k in range(1,len(e)))
                assert j==J[i]
                if i<2*h:assert S[i]==p[i]+l[i]
                counts['binary input coordinate identities']+=1
            if h==t:
                def extra(i):return J[i]-c[i]+get(S,i-t)
                assert sum(extra(t+v) for v in u)==c[2*t]-S[t]+get(p,t-D)
                assert sum(extra(2*t+v) for v in u)==c[3*t]-S[2*t]+get(p,2*t-D)+e[3]*get(l,2*t-2*D)
                for i in range(m+1):
                    assert J[t+i]==c[t+i]-S[i]+get(p,i-D)+get(l,i-2*D)
            else:
                for i in range(-D,2*t+1):
                    assert get(J,t+i)==get(c,t+i)-get(S,i-D)+get(p,i)+get(l,i+D)+(e[3] if i==2*t else 0)
            counts['oriented norm comparisons']+=1

def signs():
    for den in (17,31,61):
        for num in range(1,den):
            a=Q(num,den)
            for l in range(1-den,den):
                for p in range(-abs(l),abs(l)+2):
                    b=p+(1-a)*l
                    if not 0<=b<=1:continue
                    S=p+l
                    if l<0:assert p>0 and S<=0 and b>0
                    if l>=0: assert S>=0 and (p<=0 or (l==0 and p==1))
                    if l<=1:assert p>=0 and S<=1
                    if l<0:
                        for prev_l in range(-den,den):
                            if p+prev_l<=0:assert prev_l<0
                    counts['two-coordinate sign cases']+=1

if __name__=='__main__':
    compare(); signs()
    for k,v in sorted(counts.items()):print(f'{k} = {v}')
