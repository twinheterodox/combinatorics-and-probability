"""Direct small-label enumeration for the three-indicator lemma."""
from collections import Counter
from itertools import product


def patterns(n):
    # Encode a polynomial as an integer in base 128 for exact multiplication.
    # Every product coefficient is at most n+1. The candidate linear
    # combinations below have magnitude less than 128 per coefficient.
    assert 8*(n+1)<128
    bs=[128**i for i in range(2*n+1)]
    def coeff(k,j):
        return k//bs[j]%128 if j<=2*n else 0
    tally=Counter()
    # All ordered disjoint triples with first mask containing 0 and both
    # other masks nonempty, numbered by first occurrence.
    for word in product(range(4),repeat=n):
        if 2 not in word or 3 not in word or word.index(2)>word.index(3): continue
        tally['all']+=1
        f=word.index(2)+1
        if word.index(3)+1!=2*f:continue
        tally['2f']+=1
        F,G,H=[sum(bs[j] for j,i in enumerate((1,)+word) if i==k) for k in (1,2,3)]
        # At 2f the only possible dependence has G^2-FH on the left.
        # Solve for its two unknown constants in orders 3f and 4f using
        # the actual convolution coefficients, without the pattern lemma.
        a,b,c,e=G*G,F*H,G*H,H*H
        i=coeff(a,3*f)-coeff(b,3*f)
        j=coeff(a,4*f)-coeff(b,4*f)-i*coeff(c,4*f)
        if any(coeff(a,k)-coeff(b,k)!=i*coeff(c,k)+j*coeff(e,k) for k in range(2*n+1)):
            continue
        y=bs[f]
        if (i,j)==(0,0): assert (G,H)==(F*y,F*y*y)
        elif (i,j)==(0,2):
            L=H//(y*y)
            assert F==L*(1+y**4) and G==L*(y+y**3)
        elif (i,j)==(-1,1):
            L,r=divmod(H,y*y+y**3)
            assert not r and all(coeff(L,k) in [0,1] for k in range(n+1))
            assert F==L*(1+y**5) and G==L*(y+y**4)
        else:raise AssertionError((word,i,j))
        tally[i,j]+=1
        if F>max(G,H):
            tally['endpoints']+=1
            assert G.bit_length()+7*f==F.bit_length()
    assert all(tally[k]>0 for k in [(0,0),(0,2),(-1,1)])
    print('Disjoint triples in [0,%d]:'%n,dict(tally))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    patterns(10)
