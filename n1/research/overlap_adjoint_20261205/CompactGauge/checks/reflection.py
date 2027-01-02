"""Nonsplit compact central product, finite projection, cuts and temporal signs."""
from fractions import Fraction as Q
from itertools import permutations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, block, det, ident, kron, mul, scale, tr, sub
from frame import subsets


def central_product():
    # (SU(2) x Q8)/(-1,-1), times a component S3 acting by permutations
    # of three extra simple factors. Spatial holonomy [i] central in F.
    I = ident(2)
    i = [[1j,0],[0,-1j]]
    j = [[0,1],[-1,0]]
    assert mul(i,j)==scale(mul(j,i),-1)
    assert mul(i,i)==mul(j,j)==scale(I,-1)
    unit=(0,1,2)
    elements=list(product(range(2),range(2),permutations(unit)))
    def times(x,y):
        a,b,p=x
        c,d,q=y
        return a^c,b^d,tuple(p[h] for h in q)
    def lift(x):
        a,b,p=x
        return mul(i if a else I,j if b else I)
    def action(x):
        a,b,p=x
        P=sub(ident(3),range(3),p)
        q=lift(x)
        qi=[[z.conjugate() for z in row] for row in tr(q)]
        assert mul(q,i,qi)==scale(i,(-1)**b)
        # The two class functions 1, tr(U) on U i transform by 1,(-1)^b.
        # On the tensor of doublets (-1,-1) is the identity.
        low=kron([[1,0],[0,(-1)**b]],P)
        high=kron(kron(I,q),P)
        return block(low,[[0]*12 for _ in range(6)],[[0]*6 for _ in range(12)],high)
    matrices={x:action(x) for x in elements}
    center=[[x*(1 if i<6 else -1) for x in row] for i,row in enumerate(ident(18))]
    # The surviving first block is itself invariant under the connected gauge.
    gauge=scale(add(ident(18),center),Q(1,2))
    restricted={x:mul(gauge,M) for x,M in matrices.items()}
    outside=0
    for x,y in product(elements,repeat=2):
        z=times(x,y)
        assert mul(restricted[x],restricted[y])==restricted[z]
        if mul(lift(x),lift(y))!=lift(z):
            assert mul(lift(x),lift(y))==scale(lift(z),-1)
            outside+=1
    assert outside==216
    # Normalized averages, unweighted and with the sign of the exit.
    for b in (0,1):
        A=scale(add(*(scale([row[:6] for row in M[:6]],(-1)**(b*x[1]))
                      for x,M in restricted.items())),Q(1,len(elements)))
        assert A==tr(A)==mul(A,A)
        assert A==[[Q(int(k//3==l//3==b),3) for l in range(6)] for k in range(6)]
    K=restricted[0,1,unit]
    assert K[3][3]==-1 and K[0][0]==1
    return outside


def offsets():
    for n in (32,64,128,256):
        w=n//4
        for x,start,stop in product(range(n),range(4),range(4)):
            # Bad when the shifted box cuts the inflated interval.
            bad=sum((x-start-b)//w != (x+stop-b)//w for b in range(w))
            assert bad==min(start+stop,w)
    assert Q(19,20)*Q(1,5)-Q(1,20)>Q(1,8)
    assert Q(1,8)*Q(2,3)==Q(1,12)
    assert (1-Q(1,5))*Q(2,3)==Q(8,15)>Q(1,2)
    for n in (4,6,8,10,12):
        for x,p in product(range(-2*n,2*n),range(n)):
            def signed(x):
                return x%n,(-1)**(x//n%2)
            z,s=signed(2*p+1-x)
            t,r=signed(2*p+1-z)
            assert (t,s*r)==signed(x)
            assert signed(x+n)==(x%n,-signed(x)[1])


def traces():
    for n in range(1,7):
        A=[[(i-2*j)**2+int(i==j)+2*int(i+1==j) for j in range(n)] for i in range(n)]
        for s in (-1,1):
            assert det(add(ident(n),scale(A,-s)))==sum(
                (-s)**len(occ)*det(sub(A,occ,occ)) for occ in subsets(n))


if __name__=="__main__":
    print("Nonsplit lifts with a central discrepancy in",central_product(),"products.")
    offsets()
    traces()
    print("PASS connected projection, temporal projector, short margins and spin closure")
