"""Independent exact finite checks for R118 outer one-fixed-leg review.

No claim these synthetic finite transfer/central spin weights are the Wilson law;
they check the algebra used in the original-source analytical argument.
"""
from itertools import product
from fractions import Fraction as Q
import sympy as S
from sympy import I
r=S.Rational

def eq(a,b):
    return all(x.expand()==0 for x in a-b)
# Chronological W signs and compatibility for an actual AP spatial and clock
# shift at a nonconstant profile, real noncommuting adjoint link rotations.
eps=S.Matrix([[0,1],[-1,0]]); Z=S.zeros(2); Id=S.eye(2)
blk=lambda a,b,c,d:a.row_join(b).col_join(c.row_join(d))
ch=blk(Z,eps,eps,Z); gt=S.diag(1,1,-1,-1)
sig=(S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1))
g=[blk(Z,I*p,-I*p,Z) for p in sig];g5=g[0]*g[1]*g[2]*gt
coh=blk(Z,eps,Id,Z)
for p in sig:
    G=blk(Z,I*p,-I*p,Z)
    expect=blk(I*eps*p,Z,Z,-I*p*eps)
    assert eq(coh.T*ch*G*coh,expect)
    assert eq(-ch*G.T*ch,-G) and eq(G.H,-g5*G*g5)
    assert eq(coh.T*ch*G*(S.eye(4)+gt)*coh/2,blk(Z,Z,Z,-I*p*eps))
    assert eq(coh.T*ch*(S.eye(4)+gt)*G*coh/2,blk(I*eps*p,Z,Z,Z))

# Gaussian full Fock contact formulas and overlapping counter-controls.
n=4; d=2**n; fI=S.eye(d); FZ=S.zeros(d)
cs=[]
for j in range(n):
    cs.append(S.SparseMatrix(d,d,{(m^(1<<j),m):(-1)**((m%2**j).bit_count()) for m in range(d) if m>>j&1}))
ds=[a.T for a in cs]
a0=r(1,7)*cs[0]*cs[1]+r(1,11)*cs[2]*cs[3]
D=S.diag(*[S.prod(r(2+j,3+j) for j in range(n) if m>>j&1) for m in range(d)])
J=(fI+a0+a0*a0/2)*D; C=J*J.H; Ci=C.inv()
def make(u,v):
    U,V=u,v
    CF=U*C+C*V
    return U,V,Ci*CF,CF*Ci
def lit(f,h):
    u,v,a,b=f;w,z,ar,br=h
    return u*w*C+u*C*z-w*C*v+C*v*z
def gram(f,h):
    u,v,a,b=f;w,z,ar,br=h
    return v*(Ci*w*C)+(Ci*w*C)*v
marks=[make(cs[i],r(i+1,5)*ds[(i+1)%4]) for i in range(4)]
# Additional pure fields and same-mode overlap cases
marks += [make(c,FZ) for c in cs]+[make(FZ,c) for c in ds]
nc=0;nonzero=0
for f,h in product(marks,repeat=2):
    u,v,a,b=f;w,z,ar,br=h
    g0=gram(f,h)
    assert eq(g0,g0[0,0]*fI)
    assert eq(lit(f,h),b*C*ar-C*g0)
    assert eq(g0,v*(ar-z)+(ar-z)*v)
    left=(b-u)*w+w*(b-u)
    assert eq(g0,left) # scalar invariant under C conjugation
    if g0!=FZ:nonzero+=1
    nc+=1
assert nonzero>0
# Exact pair center signs and exceptional adjacent contact formula, disjoint
# neighborhoods (0,1),(2,3), C gaussian couples within each neighborhood.
# k acts on an ancillary gauge coordinate, not Fock; raw marks can depend
# on separate gauge components. This simple fixture checks central K ordering.
k0=S.Matrix([[r(2,3),r(1,7)],[r(1,7),r(3,5)]])
k=S.kronecker_product(k0,fI);ki=k.inv();K=k*k
C2=S.kronecker_product(S.diag(1,r(4,5)),C)
X=k*C2*k
paircount=0
for left,right in product([0,1],[2,3]):
    fs=[make(cs[left],r(1,3)*ds[left]),make(FZ,ds[1-left])]
    hs=[make(cs[right],r(1,5)*ds[right]),make(cs[5-right],FZ)]
    f,g=fs;h,i=hs
    aa,bb=f[2],g[3];dd,ee=h[2],i[3]
    # separate raw supports: anchor x has gauge factor M_x, y matrix-independent
    # Fock leg so cross-shuffle of opposite half powers is permitted.
    M=S.diag(r(2,7),r(4,5))
    a=S.kronecker_product(M,aa);b=S.kronecker_product(S.eye(2),bb)
    c=S.kronecker_product(S.eye(2),dd);e=S.kronecker_product(S.eye(2),ee)
    Px=ki*a*K*b*ki;Py=ki*c*K*e*ki
    assert eq(X*Px*X,k*C2*a*K*b*C2*k)
    D0=ki*Px*k
    assert eq(D0,K.inv()*a*K*b)
    # disjoint contact maps on the two source slices.
    assert eq(gram(f,h),FZ) and eq(gram(g,i),FZ) and eq(gram(g,h),FZ)
    assert eq(lit(f,h),C*aa*dd)
    assert eq(lit(g,i),bb*ee*C)
    assert eq(Px*Py,-ki*a*c*K*b*e*ki)
    assert eq(X*Px*X*Py*X,k*C2*a*K*b*C2*c*K*e*C2*k)
    paircount+=1

# Positive spectral pair-difference, including ties, oriented complex elements,
# and energy of BOTH Hermitian components of midpoint coefficients.
from random import Random
rng=Random(11818); npair=0
for lam in [(r(2),r(1),r(1),r(1,4)),(r(3),r(2),r(1),r(1,10))]:
    for N in (6,10):
        p=[v**N/sum(x**N for x in lam) for v in lam]; B=S.Matrix(4,4,lambda *_:rng.randrange(-4,5)+I*rng.randrange(-4,5))
        def sq(x):return (x*x.conjugate()).expand()
        diff=sum((p[i]-p[j])*(1-lam[j]/lam[i])*sq(B[i,j]) for i,j in product(range(4),repeat=2))
        pair=sum(p[i]*(1-(lam[j]/lam[i])**N)*(1-lam[j]/lam[i])*(sq(B[i,j])+(lam[i]/lam[j])*sq(B[j,i])) for i in range(4) for j in range(i+1,4))
        assert diff==pair and pair>=0
        for H in ((B+B.H)/2,(B-B.H)/(2*I)):
            en=sum(p[i]*(1-lam[j]/lam[i])*(1-(lam[j]/lam[i])**(N-1))*sq(H[i,j]) for i in range(4) for j in range(i+1,4))
            assert 0<=en<=pair
            npair+=1
# Uniform fixed-link spin moment absorption, independent path length:
# (1+j+d)^s ≤ (1+d)^s (1+j)^s; using exp(j/β) price via Taylor
# (1+j)^s ≤ C_s β^s exp(j/β) for β≥1.
nmom=0
from math import factorial
for j,d,s,beta in product(range(0,50,3),range(0,20,3),[1,2,4,8],[1,5,16,64]):
    x=Q(j,beta)
    exp_lo=sum(x**k/Q(factorial(k)) for k in range(s+1))
    assert (1+j+d)**s <= (1+d)**s*(1+j)**s
    assert (1+j)**s<=2**s*factorial(s)*beta**s*exp_lo
    nmom+=1
# Rate of near angular and raw path residual: log(10/7)>6/17 by
# atanh series, .99*.54>.52, strict hard but not all-clock tail for .7^L.
assert Q(99,100)*Q(27,50)>Q(13,25)
assert 8*Q(11,10)*Q(6,17)>3
assert 8*Q(13,25)>3
print('3 exact native spin pair sign sets; full Fock contact identities:',nc,'with',nonzero,'nonzero contacts')
print('Disjoint pair equal/adjacent-cut exact checks:',paircount,'; Hermitian spectral pair inequalities:',npair,'; fixed-link spin polynomial bounds:',nmom)
