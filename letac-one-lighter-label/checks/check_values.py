"""Partner diversity checks for Section 7. Run with assertions enabled."""
from itertools import product
from check import prefixes, counts, get, Q
from check_end_gap import div_u

def leading():
    # Use division by U successively with all possible low digits up to 2r.
    # Only C(0)=C_r=1 and U_{2r}<=C_{2r} are imposed.
    for r in range(1,7):
        for u2,c2 in ((0,0),(0,1),(1,1)):
            u=[0,r]+([2*r] if u2 else [])
            for bits in product((0,1),repeat=2*r-2):
                c=[1]+list(bits[:r-1])+[1]+list(bits[r-1:])+[c2]
                v=div_u(c,u)
                for j in range(1,15):
                    v=div_u(v,u)
                    assert v[0]==1 and v[r]==-j
                    assert 2*v[2*r]==2*c2+(j+1)*(j-2*u2)
                    if j>=3:assert len(set([0,v[0],v[r],v[2*r]]))==4
                    counts['coefficients at three positions']+=1

def compact():
    # Test the forced quadratic on all prefixes through 2t that exist
    # in the shorter configuration. No algebraicity assumed here.
    for r in range(2,10):
        for t in range(r+1,2*r):
            for s in range(t+1,2*r+1):
                if t+s<3*r: continue
                u=[0,r,t+s-r,t+s]
                for a in (Q(1,5),Q(3,7),Q(5,8)):
                    for b,c in prefixes(u,t,a,2*t):
                        assert b[t-r]==0 and b[2*t-r]==0
                        assert b[t+r]==a
                        assert b[2*t]==1-a+a**2
                        if a>Q(1,2): assert b[2*t]+a*b[t+r]>1
                        counts['short configuration prefixes']+=1
    # Relax away all dependence between the eight binary digits.
    # Directly solve for e4 from E, with no guessed search bound.
    possible=set()
    for j1,j2,j3,c3,j4,c4,js,jearly in product((0,1),repeat=8):
        E=(j1-1)+(j2-1)+(j3-c3)+(j4-c4)+1-js
        assert -4<=E<=3
        if E%(2+jearly)==0:
            e4=1+E//(2+jearly)
            possible.add(e4)
            assert -1<=e4<=2
        counts['short configuration endpoint choices']+=1
    assert possible=={-1,0,1,2}
    # For a fixed e4, bound integer e5 from (e4-1)*a < e5 < e4*a.
    cases={(u,v) for u in possible
           for v in range(min(u-1,0)+1, max(u,0)) if v}
    assert cases=={(-1,-1),(2,1)}
    from check import multiply
    assert multiply([1,-1], [1,0,-1,0,-1]) == [1,-1,-1,1,-1,1]
    p=lambda x:x**5-x**4+x**3-x**2+2*x-1
    assert p(Q(1,2))<0<p(Q(3,5))
    assert 4*4-4*5*3<0  # discriminant in the derivative
    assert -p(-4)==1369
    assert Q(1369)/(4+Q(3,5))+2*(2-Q(3,5)) > 300
    counts['quintic coefficient pairs before factoring']+=len(cases)


def eleventh_value():
    # Vary every free binary digit up to the index needed for the
    # comparison. Later digits cannot change the decisive coefficients.
    for r in range(1, 5):
        for s in range(r+1, 4*r+1):
            if s == 2*r:
                continue
            for u2, u3 in ((0, 0), (1, 0), (1, 1)):
                if u2 and (s < 2*r or s == 3*r):
                    continue
                v = 3*r if u2 else 2*r
                u = [0, r] + [i*r for i, bit in ((2, u2), (3, u3)) if bit]
                ones = set(u) | {s}
                # For s<v the units below s are complete multiples of r,
                # so the forced zeros of B transfer to C at s-kr.
                zeros = {s-i for i in u if 0 < i < s < v}
                if u3:
                    zeros.add(3*r-s)
                assert ones.isdisjoint(zeros)
                free = sorted(set(range(v+1)) - ones - zeros)
                for digits in product((0, 1), repeat=len(free)):
                    c = [int(i in ones) for i in range(v+1)]
                    for i, digit in zip(free, digits):
                        c[i] = digit
                    q = []
                    f = c
                    for _ in range(5):
                        f = div_u(f, u)
                        q.append(f)
                    if u3:
                        assert q[3][v] == -1
                        assert get(q[4], v-s) == 0
                        assert q[3][v] not in (q[3][0], q[3][r], q[3][2*r])
                        assert 3*r < 2*s
                        counts['eleventh value with both units'] += 1
                    else:
                        assert v < 2*s and v != s and v-s < r
                        assert q[2][v] == c[v] + (2 if u2 else 3) >= 2
                        assert get(q[3], v-s) == get(c, v-s)
                        if get(q[3], v-s):
                            assert q[2][s] == 1 < q[2][v]
                            assert q[3][0] == 1 and q[3][r] != 1
                            if s > 2*r:
                                assert q[3][2*r] != 1
                            counts['cubic comparisons with equal leading term'] += 1
                        else:
                            assert q[2][v] not in (q[2][0], q[2][r])
                        counts['eleventh value with missing unit'] += 1


def repeated_contributors():
    # Use sample weights in the quintic interval. Test local products
    # through 2y+2r, without imposing algebraic degree or the other end.
    for r in range(1, 5):
        for t in range(2*r+1, 2*r+5):
            for s in range(t+1, t+5):
                u = [0, r, t+s-r, t+s]
                assert t+s+4*r < 2*(t+s)
                for y in (t, s):
                    for a in (Q(8, 15), Q(4, 7), Q(7, 12)):
                        for b, c in prefixes(u, y, a, 2*y+2*r):
                            assert [b[y+i*r] for i in range(3)] == [1-a, a, 1-a]
                            assert b[2*y] <= 1-a*a < 1-a+a*a
                            for w in (2*y, 2*y+r, 2*y+2*r):
                                assert c[w] == 1
                                assert sum(get(b, w-i) > 0 for i in u) >= 2
                            counts['three repeated contributions from one end'] += 1


def example():
    # Work in Z[a]. Each list is in increasing powers of the indeterminate.
    u=[0,9,20,29]
    b=[[0]*5 for _ in range(40)]
    for indices,coeffs in [
        ([0,2],[1]), ([8,10],[1,-1]), ([16,18],[1,-1,1]),
        ([17,19,30],[0,1]), ([24],[1,-1,1,-1]),
        ([25,27,38],[0,1,-2]), ([26],[1,-2,1,-1]),
        ([32],[1,-1,1,-1,1]), ([33],[0,1,-2,3]),
        ([34],[1,-2,4,-1,1]), ([35],[0,2,-2,3]), ([36],[0,0,1])
    ]:
        for i in indices:
            b[i][:len(coeffs)]=coeffs
    # Substitute a = z/(2+2z), z nonnegative. Clear (2+2z)^4.
    # Nonnegative coefficients suffice and the limit covers a=1/2.
    from math import comb
    occupied={0,2,*range(8,12),*range(16,21),22,*range(24,39)}
    for i,row in enumerate(b):
        for k in range(5):
            assert sum(row[j]*2**(4-j)*comb(4-j,k-j) for j in range(k+1))>=0
        product_row=[sum(b[i-h][j] for h in u if h<=i) for j in range(5)]+[0]
        if i>=8:
            for j,coef in enumerate(b[i-8]):
                product_row[1+j]+=coef
        if i == 39:
            assert product_row == [1,1,0,0,0,0]
        else:
            assert product_row==[int(i in occupied)]+[0]*5
        counts['irregular example polynomial identities']+=1

if __name__=='__main__':
    assert __debug__
    leading()
    compact()
    eleventh_value()
    repeated_contributors()
    example()
    for name,v in sorted(counts.items()):print(f'{name} = {v}')
