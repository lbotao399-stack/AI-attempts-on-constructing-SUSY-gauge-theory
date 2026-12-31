#!/usr/bin/env python3
"""Exact finite controls only; the actual Wilson inverse bound is analytic."""
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from math import isqrt
import sympy as s
rng=Random(208143)
I=s.I; eye=s.eye(2); zero=s.zeros(2)
pauli=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
def block(A,B,C,D):return A.row_join(B).col_join(C.row_join(D))
gamma=[block(zero,eye,eye,zero)]+[block(zero,I*p,-I*p,zero) for p in pauli]
for a,b in product(range(4),repeat=2):
    assert gamma[a]*gamma[b]+gamma[b]*gamma[a]==2*s.eye(4)*int(a==b)
pairs=list(combinations(range(4),2)); mats=[gamma[a]*gamma[b] for a,b in pairs]
# Chiral block and deterministic insertion coefficients, all exact rational.
for _ in range(96):
    f=[s.Rational(rng.randrange(-7,8),rng.randrange(1,6)) for p in pairs]
    fdict=dict(zip(pairs,f)); u=[fdict[2,3],-fdict[1,3],fdict[1,2]]; t=[fdict[0,j] for j in (1,2,3)]
    up=[x-y for x,y in zip(u,t)]; um=[x+y for x,y in zip(u,t)]
    Fm=sum((a*m for a,m in zip(f,mats)),s.zeros(4)); cur=Fm*gamma[0]
    assert cur[:2,:2]==zero and cur[2:,2:]==zero
    for U,A in [(up,cur[:2,2:]),(um,cur[2:,:2])]:
        assert (A-sum((I*x*p for x,p in zip(U,pauli)),zero)).applyfunc(s.simplify)==zero
        assert s.simplify(A.det()-sum(x*x for x in U))==0

# Actual unique displaced positive edge in original four clover paths.
def paths(x,L):
    def get(steps):
        y=list(x); E=[]
        for d,sgn in steps:
            if sgn<0:y[d]=(y[d]-1)%L;E.append((tuple(y),d,sgn))
            else:E.append((tuple(y),d,sgn));y[d]=(y[d]+1)%L
        assert tuple(y)==x;return E
    out={}
    for i,j in pairs:
        out[i,j]=[get([(i,1),(j,1),(i,-1),(j,-1)]),get([(j,1),(i,-1),(j,-1),(i,1)]),get([(i,-1),(j,-1),(i,1),(j,1)]),get([(j,-1),(i,1),(j,1),(i,-1)])]
    return out
geom=0
for L in (3,5,7): # local odd-cell side; period 2L
    for i,j in combinations((1,2,3),2):
        for a in range(L-1):
            x=[0]*4;x[i]=L-1;x[j]=a;x=tuple(x)
            y=list(x);y[j]+=1; e=(tuple(y),i)
            p=paths(x,2*L); hits=[(plane,sgn) for plane,ps in p.items() for w in ps for (base,d,sgn) in w if (base,d)==e]
            assert hits==[((i,j),-1)]
            assert e[0][i]//L!=(e[0][i]+1)//L
            # derivative (P-P^-1)/8, then gstep/g=1/2
            assert F(hits[0][1],1)*F(2,8)*F(1,2)==F(-1,8)
            geom+=1

# Exact arbitrary correlated positive color-scalar covariance fixtures.
# one unique spatial normalized coefficient survives in both chiral forms.
J=s.Matrix([[0,1],[-1,0]])
for _ in range(100):
    n=5; k=s.Rational(rng.randrange(1,5),8); R=s.Matrix(n,n,lambda i,j:s.Rational(rng.randrange(-2,3),4)); C=k*s.eye(n)+R*R.T
    B=s.Matrix(6,n,lambda i,j:s.Rational(rng.randrange(-3,4),8))
    B[:,0]=s.Matrix([0,0,0,s.Rational(-1,8),0,0]) # pair order 01,02,03,12,13,23
    W=B*C*B.T
    U=s.Matrix([[0,0,0,0,0,1],[0,0,0,0,-1,0],[0,0,0,1,0,0]])
    T=s.Matrix([[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0]])
    ds=[]
    for S in (U-T,U+T):
        d=s.trace(S*W*S.T); assert d>=k/64;ds.append(d)
    # Direct expected minor from actual gamma matrix coefficients.
    rowblocks=[[(m*gamma[0])[:2,2:] for m in mats],[(m*gamma[0])[2:,:2] for m in mats]]
    for d,bs in zip(ds,rowblocks):
        v=sum(W[a,b]*(bs[a][0,0]*bs[b][1,1]-bs[a][0,1]*bs[b][1,0]) for a,b in product(range(6),repeat=2))
        assert s.simplify(v-d)==0
    Dp=s.diag(s.zeros(6),s.kronecker_product(ds[0]*J,s.eye(3)))
    Dm=s.diag(s.kronecker_product(ds[1]*J,s.eye(3)),s.zeros(6))
    assert Dp.rank()==Dm.rank()==6 and (Dp+Dm).rank()==12
    assert (Dp+Dm).T*(Dp+Dm)==s.diag(*([ds[1]**2]*6+[ds[0]**2]*6))

# Algebraic two-site crossing fixture, rational skew invertible A, offsite
# inverse block is a scalar matrix with exactly computable op norm.
inv=0
for _ in range(180):
    a,b,h=[s.Rational(rng.randrange(1,7),rng.randrange(1,5)) for i in range(3)]
    A=block(a*J,h*eye,-h*eye,b*J)
    if A.det()==0:continue
    G=A.inv(); O=G[2:,:2]
    assert O==O[0,0]*eye
    eps=abs(O[0,0]); M=max(a+h,b+h)
    assert eps>=h/(M*(M+h))
    inv+=1

# Source unitary exterior-square coefficients: exact Givens rotations.
minors=0
for _ in range(80):
    S=s.eye(4)
    for step in range(5):
        i,j=rng.sample(range(4),2); a,b=rng.choice([(3,4),(5,12),(8,15)])
        c=s.Rational(a,isqrt(a*a+b*b));d=s.Rational(b,isqrt(a*a+b*b)) # exact integer hypotenuse values unsurprising
        G=s.eye(4);G[i,i]=G[j,j]=c;G[i,j]=d;G[j,i]=-d;S=S*G
    assert S.T*S==s.eye(4)
    W=s.Matrix(6,6,lambda i,j:S.extract(pairs[i],pairs[j]).det());assert W.T*W==s.eye(6)
    assert all(abs(x)<=1 for x in W);minors+=36

# Degree-two diagonal dressing in a polynomial truncation grade variable.
for _ in range(160):
    P=s.Matrix(3,3,lambda i,j:rng.randrange(-4,5)); D=s.diag(P[0,0],P[1,1],P[2,2]); O=P-D
    # P has exterior degree two; formal t marks that degree.
    # Truncate modulo t^5 and multiply the exact finite inverse polynomial.
    K=[s.zeros(3)]+[((-D)**k)*O for k in range(4)]
    assert K[1]==O
    reco=[K[0]]+[K[k]+D*K[k-1] for k in range(1,5)]
    assert reco==[s.zeros(3),O,s.zeros(3),s.zeros(3),s.zeros(3)]
    d,h,M,rho=[F(rng.randrange(1,8),rng.randrange(1,8)) for i in range(4)]
    q=rho*rho*d*h/(2*M*(M+h)); threshold=2*M*(M+h)
    if rho*rho*d*h>=threshold:assert q>=1
print(f'PASS Clifford16, chiral96, displaced-edge{geom}, covariance/rank100, skew crossing inverse{inv}, unitary wedge minors{minors}, degree/radius160')
