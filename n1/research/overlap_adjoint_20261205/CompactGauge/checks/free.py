"""Central profiles, birth contacts and conditional Gaussian contractions."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import ident,tr,mul,add,scale,det


def test_coherent():
    for count in (1,4,9,16,25,36):
        root=next(i for i in range(1,count+1) if i*i==count)
        weights=[Q(1,root)]*count
        assert sum(v*v for v in weights)==1
        assert sum(weights)**2==count
        # Repeated data on a physical cube of side 1, h divides 1/a.
        a=Q(1,3**count)
        noise=Q(0)
        for i,j in product(range(count),repeat=2):
            total=sum(a*3**(l-1) for l in range(1,min(i,j)+1))
            assert total==a*(3**min(i,j)-1)/2
            noise+=total*weights[i]*weights[j]
        direct=sum(a*3**(l-1)*sum(weights[l:])**2 for l in range(1,count))
        assert noise==direct
        cost=sum(a*3**k*weights[k]**2 for k in range(count))
        # (sqrt(3)-1)^(-2)=1+sqrt(3)/2
        assert noise<=cost or (noise-cost)**2<=Q(3,4)*cost**2
    # One spatial line of a block-constant 4D array. Sign changes are a flat frame.
    n=81
    v=[Q(k*k-6*k-12,13) for k in range(n)]
    signs=[1 if k%5 in (0,1) else -1 for k in range(n)]
    def projection(v,h):
        p=[]
        for b in range(0,len(v),h):
            mean=sum(signs[k]*v[k] for k in range(b,b+h))/h
            p.extend(signs[k]*mean for k in range(b,b+h))
        return p
    p=[projection(v,3**i) for i in range(5)]
    for i,j in product(range(5),repeat=2):
        assert projection(p[i],3**j)==p[max(i,j)]
    pieces=[[a-b for a,b in zip(x,y)] for x,y in zip(p,p[1:])]+[p[-1]]
    assert sum(t*t for q in pieces for t in q)==sum(t*t for t in v)
    assert all(sum(t*u for t,u in zip(y,z))==0 for i,y in enumerate(pieces) for z in pieces[:i])


def test_conditional():
    # A rank-two observation in a four-coordinate noise. Use one projector
    # distinct from both the ambient identity and the conditioned projection.
    T=scale([[3,-1,-1,-1],[-1,3,-1,-1],[-1,-1,3,-1],[-1,-1,-1,3]],Q(1,4))
    W=scale([[3,4,0,0],[0,0,4,3]],Q(1,5))
    assert mul(W,tr(W))==ident(2)
    H=mul(T,tr(W))
    P=mul(T,tr(T))
    missing=mul(H,tr(H))
    Q0=add(P,scale(missing,-1))
    A=mul(T,add(ident(4),scale(mul(tr(W),W),-1)))
    assert mul(A,tr(A))==Q0 and mul(A,tr(W))==[[0,0]]*4
    assert missing!=P and det(missing)==0
    # Matchings of any degree in the original unobserved coordinates.
    joint=P
    @lru_cache(None)
    def wick(indices,c):
        if not indices:
            return 1
        if len(indices)%2:
            return 0
        cov=(joint,Q0,missing)[c]
        return sum(cov[indices[0]][indices[j]]*wick(indices[1:j]+indices[j+1:],c)
                   for j in range(1,len(indices)))
    cases=0
    for q in (0,2,4,6,8):
        for ids in combinations_with_replacement(range(4),q):
            value=0
            for mask in range(1<<q):
                if mask.bit_count()%2:
                    continue
                yes,no=tuple(x for j,x in enumerate(ids) if mask>>j&1),tuple(x for j,x in enumerate(ids) if not mask>>j&1)
                value+=wick(yes,1)*wick(no,2)
            assert value==wick(ids,0)
            cases+=1
    # z^T U z-tr U, for two ends joined by a single spin edge.
    M=[[i*j+i*i-j*3+1 for j in range(4)] for i in range(4)]
    U=mul(tr(H),M,H)
    cost=sum(M[i][j]*missing[i][j] for i,j in product(range(4),repeat=2))
    assert sum(U[i][i] for i in range(2))==cost and cost!=0
    return cases


def test_powers():
    for j in range(1,5):
        for v in range(max(2,j),2*j+1):
            assert 3*j+4*(v-j)-4*(v-1)==4-j
            assert -4+j+(5-j)==1
    for q in range(1,7):
        n=12
        a=Q(3,n)
        for m in (Q(0),Q(1,n),Q(1,2*n)):
            for k in range(0,4*q+1,2):
                assert n**(2*q)*m**(2*q-k//2)*a**(k//2)==(
                    (n*m)**(2*q-k//2)*(a*n)**(k//2))
    for s in range(5):
        R=3**s
        assert Q(1,R)**3*R**2==Q(1,R)


if __name__=='__main__':
    test_coherent()
    cases=test_conditional()
    test_powers()
    print("central widths, shared noise, %d Gaussian identities, missing trace, saturation and shells passed"%cases)
