"""Endpoint identities, periodic affine sums and collision multipliers."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import numpy as np
from finite import spin_j, chir, gamma, close

C=-spin_j@chir
g=np.array(gamma)
Id=np.eye(4)
for i in range(4):
    lhs=-sum(np.einsum("ab,cs->acsb",(g[i]@g[j]-g[j]@g[i])/2,g[j]) for j in range(4))
    rhs=2*np.einsum("ac,sb->acsb",g[i]@(-C),C)+np.einsum("ab,cs->acsb",Id,g[i])
    for I,J in [([0,1],[2,3]),([2,3],[0,1])]:
        close((lhs-rhs)[np.ix_(I,J,I,I)],0)
for i,j in combinations(range(4),2):
    curl=g[i]@g[j]
    S=curl@g
    T=np.array([int(k==i)*g[j]-int(k==j)*g[i] for k in range(4)])
    close(sum(g@S),0)
    close(sum(g@T),2*curl)
    close(g@curl/2,T+S/2)

# Exact five-vector elimination for all six parts, with a collar entry
# proportional to the third x coordinate at first inverse-coupling order.
rng=Random(2295)
def coeff():
    return F(rng.randrange(-25,26),5000)
def vector():
    return np.array([coeff() for _ in range(5)],dtype=object)
o1=np.array([F(0),F(0),F(1),F(0),F(0)])
o3=np.array([F(0)]*4+[F(1)])
def k(w):
    return w[2:4]-w[:2]
for _ in range(64):
    b=[vector() for _ in range(6)]
    b[3]=o3*coeff()
    w2=o3-b[2]-b[3]-b[5]
    w1=w2+o1+sum(b)
    q=w1[4]/w2[4]
    p=k(w1-q*w2)
    e=[z[4]/w2[4] for z in b]
    kap=[k(z-u*w2) for z,u in zip(b,e)]
    assert sum(e)==q-1 and all(sum(kap)==p-k(o1))
    assert p[1] and p[0]!=p[1]/2
    r=1/(p[0]-p[1]/2)
    trace=[z[1]/p[1] for z in kap]
    assert sum(trace)==1
    assert -r*sum(z[0]-z[1]/2 for z in kap)==r-1
    xi=[k(row)[1] for row in b]
    if sum(xi):
        assert xi[3]==0
        assert max(abs(v/sum(xi)) for v in xi)>=F(1,5)
    # Test exact q A - F and all signs before taking limits.
    sharp,flat,glu=coeff(),coeff(),coeff()
    D=[coeff() for _ in b]
    gauge=(sharp+flat-sum(D)+glu)/q
    vals=[-r*(z[0]-z[1]/2)*sharp-l*flat+u*gauge+d
          for z,l,u,d in zip(kap,trace,e,D)]
    assert sum(vals)==glu-gauge+r*sharp
    assert sum(vals)==-flat+(r-1)*sharp+(1-1/q)*(sharp+flat+glu)+sum(D)/q
assert F(4)*6==24
assert F(2,24)==F(1,12)

# Periodic lift with H(e,e') periodic under simultaneous shifts by L
# only.  One first moment in either kernel or the test of its root.
for L in [3,5,9]:
    H={(i,j):rng.randint(-5,8) for i in range(L) for j in range(-7,8)}
    def kernel():
        v=[rng.randint(-3,3) for _ in range(5)]
        return v+[-sum(v)]
    A,B=kernel(),kernel()
    for anchor in (0,1):
        sums=np.zeros(5,dtype=np.int64)
        for root,da,db,diff in product(range(L),range(6),range(6),range(-7,8)):
            x=root if not anchor else root+db-da-diff
            e=x+da
            ee=e+diff
            z=ee-db
            assert (x,z)[anchor]==root
            sums+=A[da]*B[db]*H[e%L,diff]*np.array([1,x,z,e,ee])
        assert not sums.any()

# A jet in an arbitrary direction detects every symmetric derivative by
# polarization.  Check derivatives on graphs before projecting to blocks.
for n in range(2,6):
    edges=list(combinations(range(n),2))
    shape=[np.array([rng.randint(-3,3) for j in range(6)],dtype=object) for _ in edges]
    unit=np.array([1,0,0,0,0,0],dtype=object)
    test=np.array([rng.randint(-4,4) for j in range(6)],dtype=object)
    total=0
    for marks in product((0,1),repeat=len(edges)):
        jet=test.copy()
        for h,m in zip(shape,marks):
            jet=np.convolve(jet,h if m else unit-h)[:6]
        total=total+jet
    assert all(total==test)
print("Both Fierz blocks, exact six-part sums, affine covariance anchors and graph jets passed")
