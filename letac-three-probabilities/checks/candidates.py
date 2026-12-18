"""Generate every cubic table allowed by the first occurrences, with exact arithmetic."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm
from fractions import Fraction
from sympy import Poly, QQ, symbols, invert

X = symbols('X')
one = Poly(1, X, domain=QQ)
a = Poly(X, X, domain=QQ)
b = one - a
w = a*b

# Order of cells in this file: a, b, u, v, ab, ub, av, uv.
@lru_cache(None)
def extra(capacity, choices):
    """All possible extra terms. a and b together already have mass one."""
    return tuple(tuple(z.count(i) for i in range(choices))
                 for size in range(capacity + 1)
                 for z in combinations_with_replacement(range(choices), size)
                 if 0 not in z or 1 not in z)


def admissible(T, L, N):
    # X^3 - T X^2 + L X - N. Unique real root in (0,1), necessarily irrational.
    disc = T*T*L*L - 4*L**3 - 4*T**3*N - 27*N*N + 18*T*L*N
    return N > 0 and 1-T+L-N > 0 and disc < 0


@lru_cache(None)
def cubics(H):
    assert not H.is_zero
    factors = [H] if H.degree() == 3 else [f for f, e in H.factor_list()[1]]
    out = []
    for f in factors:
        if f.degree() != 3:
            continue
        _, t, l, n = f.monic().all_coeffs()
        if all(c.is_Integer for c in (t,l,n)):
            M = (-int(t), int(l), -int(n))
            if admissible(*M):
                out.append(M)
    return tuple(out)


def inside(M, U, den):
    """Certify 0 < U(a) < den by enclosing the unique real root in dyadic intervals."""
    T,L,N = M
    c,d,e = U
    if e == 0:             # rational independence
        return False
    lo,hi = Fraction(0),Fraction(1)
    while True:            # U and U-den cannot vanish at a cubic irrational
        m = (lo+hi)/2
        value = c+d*m+e*m*m
        delta = (abs(d)+2*abs(e))*(hi-lo)/2
        if value + delta <= 0 or value - delta >= den:
            return False
        if delta < value < den - delta:
            return True
        if ((m-T)*m+L)*m < N:
            lo=m
        else:
            hi=m


@lru_cache(None)
def reduce_weights(M, den, U, V):
    T,L,N = M
    m = a**3-T*a**2+L*a-N*one
    inv = invert(den, m)
    red = [(h*inv).rem(m) for h in (U,V)]
    num = [[Fraction(h.nth(j)) for j in range(3)] for h in red]
    n = lcm(*(v.denominator for row in num for v in row))
    u,v = [tuple(int(h*n) for h in row) for row in num]
    if inside(M,u,n) and inside(M,v,n):
        return M,n,u,v


def candidates(cap):
    jobs = {}
    def save(tag, H, U, V, den=one):
        for M in cubics(H):
            vals = reduce_weights(M,den,U,V)
            if vals:
                jobs.setdefault(vals,set()).add(tag)

    # I. p=q<2f. At p the sum u+v is 1-h a after choosing the orientation.
    for h in range(cap-1):
        W = one-h*a
        for E,G,r,y in extra(cap-1,4):
            if r == y:
                continue
            den = (r-y)*one
            U = one-w-E*a-G*b-y*W
            V = den*W-U
            for i,j,R,Y,k in extra(cap-2,5):          # p+f
                H = den*(i*a+j*b+k*w-one)+(R+b)*U+(Y+a)*V
                save(1,H,U,V,den)

    # II. p=q=2f. Solve at 2f and 3f. At 4f there is precisely one uv.
    for E,G in extra(cap-3,2):
        W = one-w-E*a-G*b
        for i,j,r,y,k in extra(cap-2,5):
            den = b-a+r-y
            U = one-i*a-j*b-k*w-(a+y)*W
            V = den*W-U
            for I,J,R,Y,K,L,G0 in extra(cap-1,7):
                H = (I*a+J*b+K*w-one)*den**2+((R+L*b)*U+(Y+G0*a)*V)*den+U*V
                save(2,H,U,V,den)

    # III. p=2f<q<3f. Solve at 2f and q, then use the single ub at 3f.
    for E,G in extra(cap-2,2):
        U = one-w-E*a-G*b
        for i,j,r,k in extra(cap-1,4):
            V = one-i*a-j*b-r*U-k*w
            if V.degree()!=2:
                continue
            for I,J,R,Y,K in extra(cap-1,5):
                H = I*a+J*b+R*U+Y*V+K*w+U*b-one
                save(3,H,U,V)

    # IV, V. p=2f, q>=3f. The first block forces c=0 or 1 at 2f on die two.
    for c in (0,1):
        U = one-w-c*b
        for i,j,r in extra(cap-2-c,3):
            if r>1:
                continue
            V = one-U*b-c*w-i*a-j*b-r*U
            # q=3f. At 4f there are i+j copies of w, c+r of ub and one av.
            for I,J,R,Y in extra(cap-1-i-j-c-r,4):
                H = I*a+J*b+R*U+(Y+a)*V+(i+j)*w+(c+r)*U*b-one
                save(4,H,U,V)

        # q>3f. At 3f there is no v. Find v at its first occurrence.
        for i,j,r in extra(cap-1-c,3):
            if r>1:
                continue
            H = U*b+c*w+i*a+j*b+r*U-one
            if cubics(H):
                for I,J,R,K,L in extra(cap-1,5):
                    save(5,H,U,one-I*a-J*b-R*U-K*w-L*U*b)
    return jobs


def scale(n,u):
    return tuple(n*c for c in u)


def times_a(u,M):
    T,L,N=M
    c,d,e=u
    return N*e,c-L*e,d+T*e


def cell_weights(vals):
    M,n,u,v=vals
    au,av=times_a(u,M),times_a(v,M)
    aav=times_a(av,M)
    uv=tuple(u[0]*x+u[1]*y+u[2]*z for x,y,z in zip(v,av,aav))
    ub=tuple(x-y for x,y in zip(u,au))
    return [(0,n*n,0),(n*n,-n*n,0),scale(n,u),scale(n,v),(0,n*n,-n*n),
            scale(n,ub),scale(n,av),uv]


def rows(vals,cap):
    weights = cell_weights(vals)
    n = vals[1]
    # Every light row is tested, even the row a+b.
    out = [(1,1,0,0,0,0,0,0)]
    for row in extra(cap,8):
        if all(sum(b*c for b,c in zip(row,col)) == target
               for col,target in zip(zip(*weights),(n*n,0,0))):
            out.append(row)
    return sorted(out)
