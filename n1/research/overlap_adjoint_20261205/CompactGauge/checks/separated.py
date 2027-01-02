"""Exact seam, cut, clover, short-axis and separated-minor tests."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from finite import exterior
from matrix import add,ident,kron,mul,pf,scale,tr


def time_transform():
    # The cyclic inverse is checked by multiplying by the original
    # AP difference matrix, including BOTH seam entries.
    for n,r in product((4,8,32,96),(Q(1,11),Q(1,3),Q(7,8))):
        z = (1/r+r)/2
        y = [(r**k-r**(n-k))*2*r/((1+r**n)*(1-r*r)) for k in range(n)]
        def at(k):
            j,i=divmod(k,n)
            return (-1 if j%2 else 1)*y[i]
        for k in range(n):
            assert z*at(k)-(at(k-1)+at(k+1))/2==int(k==0)
            assert (at(k-1)-at(k+1))/2==(
                (r**k+r**(n-k))/(1+r**n) if k else 0)
    # pi/N < 1/10 for N>=32. Interval estimates, no grid search.
    lo,hi = Q(27,10),Q(33,10)
    assert 2*lo*4-1-hi**2-3>4
    assert (5-lo)**2+2*hi*5<39
    assert 2*64>39*Q(22,7)
    for m in (Q(0),Q(1,2),Q(1)):
        c,d=(1+m*m)*Q(1,2),(1-m*m)/(1+m*m)
        for h,w in ((3,5),(-3,5),(0,1)):
            p=Q(w+h,2*w)
            assert p+m*m*(1-p)==c*(1+d*Q(h,w))
            # Imaginary part of (1-D)conj(D_m) / sin p_4.
            assert -(1-p)*(1-m)*Q(1,2*w)-(m+(1-m)*p)*Q(1,2*w)==-Q(1,2*w)
    assert Q(512,16*10**5)+4*Q(48,10**6)*(Q(1,2)+Q(48,10**6))<Q(1,128)


def loop(base,axes,n):
    x=list(base)
    for s in axes:
        i=abs(s)-1
        if s<0:
            x[i]=(x[i]-1)%n
        yield (tuple(x),i+1), (1 if s>0 else -1)
        if s>0:
            x[i]=(x[i]+1)%n
    assert tuple(x)==base


def clover():
    for n,L in ((32,4),(32,8),(96,12),(96,24)):
        changed={((1,0,0,j),2) for j in (0,L)}
        supports=[]
        for j in (0,L):
            used=set()
            hits=[]
            for i,k in combinations(range(1,5),2):
                u=[i,k,-i,-k]
                for pos in range(4):
                    for edge,sign in loop((0,0,0,j),u[pos:]+u[:pos],n):
                        used.add(edge)
                        if edge in changed:
                            hits.append((i,k,pos,sign))
            assert hits==[(1,2,0,1)]
            supports.append(used)
        assert not supports[0]&supports[1]


def separated():
    # Two sites, two real slots each. The kernel is the constant pair.
    I=ident(4)
    C=kron(ident(2),[[0,1],[-1,0]])
    D=scale(kron([[1,-1],[-1,1]],ident(2)),Q(1,2))
    Y=add(I,scale(D,-1))
    assert mul(D,Y)==scale(D,0)
    for m in (0,Q(-1,7),Q(1,5),1):
        M=mul(C,add(D,scale(Y,m)))
        assert pf(M)==m
        # Slot at site 1 and second slot at site 0. The extra minus
        # converts left source coefficients to ordered moments.
        def moment(F):
            return -exterior(M,[F[2],I[1]]).get(3,0)
        B,A=moment(Y),-moment(D)
        assert B==Q(1,2) and A==m*B and moment(add(D,scale(Y,m)))==0
        if not m:
            assert not pf(M) and B


def short_axis():
    for multiplicities,expected in (((1,1),Q(4,3)),((2,1),2)):
        fixed=sum(k*k for k in multiplicities)-1
        size=sum(multiplicities)**2-1
        assert Q(4*fixed,size)==expected
    for sign in (1,-1):
        # Spin AP across the boundary times the adjoint involution.
        T=[[0,1],[-sign,0]]
        K=scale(add(T,scale(tr(T),-1)),Q(1,2))
        assert mul(K,tr(K))==scale(ident(2),int(sign==1))


if __name__=='__main__':
    time_transform()
    clover()
    separated()
    short_axis()
    print("AP inverses and cuts, 4 separated clover pairs, index-two saturation and short axes passed")
