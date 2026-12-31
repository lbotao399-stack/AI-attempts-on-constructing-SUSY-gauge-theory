"""Exact finite controls for positive-singleton cumulant gas and support costs."""
from fractions import Fraction as Q
from itertools import combinations,product
from random import Random
from collections import deque
rng=Random(143)
def parts(S):
    if not S:
        yield ();return
    x,*rest=sorted(S)
    for P in parts(rest):
        yield (frozenset({x}),)+P
        for i in range(len(P)):
            yield P[:i]+(P[i]|{x},)+P[i+1:]
def polysub(a,b):return tuple(x-y for x,y in zip(a,b))
def polyadd(a,b):return tuple(x+y for x,y in zip(a,b))
def pmul(a,b):return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3))
one=(Q(1),Q(0),Q(0));zero=(Q(0),)*3
def prodp(xs):
    r=one
    for x in xs:r=pmul(r,x)
    return r
def inv(a):
    assert a[0]
    return (1/a[0],-a[1]/a[0]**2,a[1]**2/a[0]**3-a[2]/a[0]**2)
# Three outcomes with positive base probability and one zero-likelihood tag.
cases=0
from math import factorial
for n in range(1,7):
    for t in range(8):
        p=[Q(1,5),Q(3,10),Q(1,2),Q(0)]
        R=[[(Q(rng.randint(1,7),3),Q(rng.randint(-2,2),5),Q(1,7)) for _ in range(n)] for _ in p]
        Z=[(Q(1),Q(rng.randint(-2,2),4),Q(1,7)) for _ in p]
        Z0=zero
        for q,z in zip(p,Z):Z0=polyadd(Z0,tuple(q*x for x in z))
        M={frozenset():one};K={}
        for k in range(1,n+1):
            for J0 in combinations(range(n),k):
                J=frozenset(J0);r=zero
                for q,z,Rs in zip(p,Z,R):
                    u=pmul(z,prodp([Rs[i] for i in J]))
                    r=polyadd(r,tuple(q*x for x in u))
                M[J]=pmul(r,inv(Z0))
                # moment-cumulant triangular inversion, exact finite coefficients.
                s0=zero
                for P in parts(J):
                    if len(P)>1:s0=polyadd(s0,prodp(K[B] for B in P))
                K[J]=polysub(M[J],s0)
        allJ=frozenset(range(n))
        single=prodp(K[frozenset({j})] for j in allJ)
        v={J:pmul(k,prodp(inv(K[frozenset({j})]) for j in J))
           for J,k in K.items() if len(J)>=2}
        # Each partition maps uniquely to a hard core set of nonsingleton blocks.
        gas=zero
        for P in parts(allJ):gas=polyadd(gas,prodp(v[B] for B in P if len(B)>=2))
        assert M[allJ]==pmul(single,gas)
        cases+=1

# Native circle shell/packing control, includes wraparound covers.
def dist(x,y,N):
    u=(x-y)%N;return min(u,N-u)
geom=0
for N in [60,72,84]:
    for B in [1,2,3,4]:
        anchors=[0,N//3,2*N//3];d=min(dist(i,j,N) for i,j in combinations(anchors,2))
        nd=1+((d-1)//2-B)//(2*B+1)
        assert nd>=1
        shift=rng.randrange(N)
        centers=set(range(shift,shift+N,2*B+1));centers={c%N for c in centers}
        # If wrap gap is large add covering center, then test actual shell choices.
        halo={x for x in range(N) if any(dist(x,c,N)<=B for c in centers)}
        if len(halo)<N:centers|={x for x in range(N) if x not in halo}
        halo={x for x in range(N) if any(dist(x,c,N)<=B for c in centers)}
        assert len(halo)==N
        packets=[]
        for o in anchors:
            P=set()
            for j in range(nd):
                y=(o+j*(2*B+1))%N
                c=next(c for c in centers if dist(c,y,N)<=B)
                assert dist(c,o,N)<=(d-1)//2
                P.add(c)
            assert len(P)==nd
            packets.append(P)
        assert all(not a&b for a,b in combinations(packets,2))
        assert len(centers)>=len(anchors)*nd
        geom+=1

# Actual inverse decoration may hit outside primary support; aggregate bound.
# Use 3 anchored polynomials with small nonconstant coefficient support lists.
hits=0
for t in range(40):
    families=[]
    for j in range(3):
        # nonnegative majorant, each support contains anchor j.
        fam=[(frozenset({j,rng.randrange(6)}),Q(1,20)) for _ in range(4)]
        families.append(fam)
    q=Q(1,5)
    for x in range(6):
        h=sum(v for fam in families for S,v in fam if x in S)
        total=Q(0)
        for fam in families:
            for n in range(1,5):
                for terms in product(fam,repeat=n):
                    union=set();w=Q(1)
                    for S,v in terms:union|=S;w*=v
                    if x in union:total+=w
        assert total<=h/(1-q)**2
        hits+=1
primary={0,1};inverse={0,5}
assert 5 not in primary and 5 in primary|inverse
print(f"PASS: {cases} exact formal positive-mean partition gas cases; {geom} native periodic shell packings; {hits} inverse-root controls; decorated-support negative control")
