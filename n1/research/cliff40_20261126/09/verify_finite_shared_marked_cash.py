"""Exact finite checks for finite-shared Hermite/marked Cash algebra.

Rational covariance/moments, toy support labels only. No physical lattice
simulation or machine proof of the native chart/analytic theorem.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product, combinations
from math import factorial
import random
rng=random.Random(143208)

def inv(A):
    n=len(A)
    a=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if a[k][i]); a[i],a[k]=a[k],a[i]
        t=a[i][i]; a[i]=[x/t for x in a[i]]
        for k in range(n):
            if k!=i:
                t=a[k][i]
                a[k]=[x-t*y for x,y in zip(a[k],a[i])]
    return [row[n:] for row in a]

def add(A,B,scale=Q(1)):
    out=A.copy()
    for k,v in B.items():
        out[k]=out.get(k,Q(0))+scale*v
        if not out[k]: del out[k]
    return out

def mul(A,B):
    C={}
    for a,x in A.items():
        for b,y in B.items():
            ab=tuple(sorted(a+b))
            C[ab]=C.get(ab,Q(0))+x*y
    return {k:v for k,v in C.items() if v}

def normal_wick(I,X,C):
    """Polynomial :X_I: with literal linear forms X and contraction C."""
    @lru_cache(None)
    def f(I):
        if not I: return {():Q(1)}
        i,*rest=I
        v=mul(X[i],f(tuple(rest)))
        for k,j in enumerate(rest):
            v=add(v,f(tuple(rest[:k]+rest[k+1:])), -C[i][j])
        return v
    return f(tuple(I))

def expect(P,C):
    @lru_cache(None)
    def mom(I):
        if not I: return Q(1)
        if len(I)%2: return Q(0)
        return sum((C[I[0]][j]*mom(I[1:k]+I[k+1:]) for k,j in enumerate(I) if k),Q(0))
    return sum((v*mom(I) for I,v in P.items()),Q(0))

def projection(C,T):
    n=len(C); invT=inv([[C[i][j] for j in T] for i in T])
    R=[[sum((C[i][j]*invT[k][l] for k,j in enumerate(T)),Q(0))
        for l in range(len(T))] for i in range(n)]
    W=[{(j,):r for j,r in zip(T,row) if r} for row in R]
    D=[[sum((R[i][k]*C[j][t] for k,t in enumerate(T)),Q(0))
        for j in range(n)] for i in range(n)]
    return W,D

def perm(A):
    n=len(A)
    return sum((prodQ(A[i][s[i]] for i in range(n)) for s in permutations(range(n))),Q(0))

def prodQ(xs):
    out=Q(1)
    for x in xs: out*=x
    return out

def SPD(n,blocks=None):
    if blocks is None: blocks=[0]*n
    U=[[Q(rng.randint(-2,2),3) if blocks[i]==blocks[j] else Q(0)
        for j in range(n)] for i in range(n)]
    return [[Q(i==j)+sum((U[i][k]*U[j][k] for k in range(n)),Q(0))
              for j in range(n)] for i in range(n)]

moments=norms=0
for _ in range(120):
    n=5; C=SPD(n); T=sorted(rng.sample(range(n),rng.randint(0,n)))
    W,D=projection(C,T); X=[{(i,):Q(1)} for i in range(n)]
    for p in range(5):
        I=tuple(rng.randrange(n) for _ in range(p))
        H=normal_wick(I,X,C); P=normal_wick(I,W,D)
        for k in range(4):
            J=tuple(sorted(rng.choices(T,k=k))) if T else ()
            F={J:Q(1)}
            assert expect(mul(F,H),C)==expect(mul(F,P),C)
            moments+=1
        norm2=expect(mul(P,P),C)
        assert norm2==perm([[D[i][j] for j in I] for i in I])
        assert 0<=norm2<=factorial(p)*prodQ(C[i][i] for i in I)
        norms+=1

# Independent base Air blocks, split each projected b-row between all
# declared base groups. Same physical mark stays shared; assignment sum is
# exactly normal-order expansion of a sum of independent Gaussians.
splits=zeros=0
for _ in range(90):
    C=SPD(6,[0,0,0,1,1,2]); T0=[0,2]; T1=[3,4]
    W,D=projection(C,T0+T1); blocks=[projection(C,T) for T in (T0,T1)]
    for p in range(1,5):
        I=tuple(rng.randrange(6) for _ in range(p))
        lhs=normal_wick(I,W,D); rhs={}
        for a in product(range(2),repeat=p):
            factors=[]
            for g,(Wg,Dg) in enumerate(blocks):
                Ig=tuple(i for i,j in zip(I,a) if j==g)
                factors.append(normal_wick(Ig,Wg,Dg))
            rhs=add(rhs,mul(*factors))
        assert lhs==rhs; splits+=1
        assert normal_wick((5,)+I,W,D)=={} # no reachable geometric read
        zeros+=1
# Correlated blocks cannot be split before true support/covariance clustering.
C=[[Q(2),Q(1)],[Q(1),Q(2)]]
W,D=projection(C,[0,1])
# One projection of z0 onto either coordinate; split over correlated reads
# produces an extra z1 term, hence is wrong.
W0,D0=projection(C,[0]); W1,D1=projection(C,[1])
assert normal_wick((0,),W,D)!=add(normal_wick((0,),W0,D0),normal_wick((0,),W1,D1))

# Finite mark tariffs, polynomial native charge, scaled root extraction.
tariffs=0
for _ in range(500):
    A=Q(rng.randrange(20),7); c=Q(rng.randrange(30),4)
    r=rng.randrange(7); k=rng.randrange(4); p=rng.randrange(r+1)
    assert (A*c)**p <= (1+A)**r*(1+c)**r
    # Exact truncated exponential (ordered distinct marks are no more).
    assert sum((A*c)**j/Q(factorial(j)) for j in range(r+1)) <= ((1+A)*(1+c))**r
    price=Q(rng.randrange(20),9)
    assert price*(1+c)**k*(1+c)**r==price*(1+c)**(k+r)
    theta=Q(rng.randint(1,40),4000); D=Q(rng.randrange(90),3)
    tau=min(Q(1),theta/(1+D))
    R=Q(rng.randint(1,30),1); q=rng.randint(1,10)
    assert tau*D<=theta and R*tau**r <= R**q*tau**p
    v=rng.randint(1,2000); delta=Q(rng.randint(1,90),10)
    th=min(Q(1,8),delta/(128*v))
    assert 4*v*3*th/delta<=Q(3,32)
    tariffs+=1

# Toy augmented spell components: marked address anchored to an actual
# base read, includes that base anchor, so no nonzero mark-only component.
def components(supports):
    left=set(range(len(supports))); ans=[]
    while left:
        C={left.pop()}
        while True:
            add={i for i in left if any(supports[i]&supports[j] for j in C)}
            if not add: break
            C|=add; left-=add
        ans.append(C)
    return ans
graphs=outside=0
for _ in range(220):
    n=5
    base=[{i*3,i*3+1} for i in rng.sample(range(8),n)]
    marks=[]
    for a in range(rng.randrange(1,5)):
        b=rng.randrange(n); j=min(base[b]); marks.append({j,j+1,rng.randrange(35)})
    Y=base+marks
    for Cc in components(Y):
        assert any(i<n for i in Cc)
        R=set().union(*(Y[i] for i in Cc)); B=set().union(*(Y[i] for i in Cc if i<n))
        for x in R-B:
            assert any(x in Y[i] and i>=n for i in Cc); outside+=1
    graphs+=1
print(f"exact projection moments={moments}, Wick L2-permanent={norms}, independent splits={splits}, zero distant row={zeros}, correlated-block negative=1")
print(f"native polynomial/tariff/extraction={tariffs}, anchored graphs={graphs}, outside-root marks={outside}")
