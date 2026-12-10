"""R118 independent exact finite checks of the literal compatible tail supplier.
No approximation to the physical continuous Wilson spectrum or ensemble is claimed.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as S
from sympy import I
rng=Random(118091); Q=S.Rational
def eq(A,B):
    return all(t.expand()==0 for t in A-B)
def kr(a,b): return S.kronecker_product(a,b)
def blk(a,b,c,d):return a.row_join(b).col_join(c.row_join(d))
eps=S.Matrix([[0,1],[-1,0]]); E=-eps; z=S.zeros(2)
sig=(S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1))
gs=[blk(z,I*p,-I*p,z) for p in sig]
g0=S.diag(1,1,-1,-1)
g=gs[0]*gs[1]*gs[2]*g0
ch=blk(z,eps,eps,z)
L=ch.inv()*g
assert L==S.diag(E,E)
assert L.T*ch==ch*g*ch
assert L*L.conjugate()==-S.eye(4)
cp=S.diag(ch,ch); gp=S.diag(g,g); lp=S.diag(L,L)
ncharge=0
for j,k in product(range(4),repeat=2):
    for coeff in [S.Integer(1), I, Q(3,11)-Q(1,7)*I]:
        B=S.zeros(8); B[j,4+k]=coeff;B[4+k,j]=-coeff
        J=cp.inv()*B; Jn=gp*J.H*gp;proj=(J+Jn)/2
        assert eq(cp*Jn,lp.T*B.conjugate()*lp)
        assert eq(Jn.T*cp,cp*Jn)
        assert eq(gp*Jn.H*gp,J)
        assert eq(gp*proj.H*gp,proj)
        assert proj.rank()<=2*J.rank(); ncharge+=1
# Actual finite Gaussian form: complex Wilson Pauli pair and real spin-scalar B (2-spin x 2-site).
N=4; dim=2**N; Z=S.zeros(dim)
cs=[]
for i in range(N):
    a=S.zeros(dim)
    for m in range(dim):
        if (m>>i)&1: a[m^(1<<i),m]=(-1)**((m%2**i).bit_count())
    cs.append(a)
ds=[c.T for c in cs]
def ext(M):
    out=S.zeros(dim)
    rr=[[i for i in range(N) if m>>i&1] for m in range(dim)]
    for i,x in enumerate(rr):
        for j,y in enumerate(rr):
            if len(x)==len(y):out[i,j]=M.extract(x,y).det() if x else 1
    return out
r=Q(1,4)
B=kr(S.eye(2),S.Matrix([[1,Q(-1,7)],[Q(-1,7),1]]))
A=sum((Q(i+1,19)*kr(I*eps*p,eps) for i,p in enumerate(sig)),S.zeros(N))
Em=kr(E,S.eye(2)); assert A.T==-A and Em.T*A.conjugate()*Em==A
pa=-sum((A[i,j]*cs[i]*cs[j] for i,j in product(range(N),repeat=2)),Z)/(2*r)
left=S.eye(dim)+pa+pa**2/2
C=left*(B.det()*ext(r*B.inv()))*left.H
# Factorization-level C K and antiunitary action, no explicit matrix inverse of C.
U=ext(Em.T)
ta=lambda x:U*x.conjugate()*U.T
assert eq(ta(C),C)
def cw(a,ops):return sum((a[0,i]*ops[i] for i in range(N)),Z)
ncar=0
for i in range(N):
    assert eq(ta(cs[i]),cw(Em[i,:],cs))
    assert eq(ta(ds[i]),cw(Em[i,:],ds)); ncar+=2
for i in range(8):
    a,d=(S.Matrix([[rng.randrange(-2,3)+I*rng.randrange(-2,3) for k in range(N)]]) for _ in range(2))
    x=cw(a,cs)+cw(d,ds)
    ur,vr=a*B/r,d+a*A.H/r
    ul,vl=a-d*A/r,d*B/r
    assert eq(C*x,cw(ur,cs)*C+C*cw(vr,ds))
    assert eq(x*C,cw(ul,cs)*C+C*cw(vl,ds))
    assert eq(ta(C*x),cw(ur.conjugate()*Em,cs)*C+C*cw(vr.conjugate()*Em,ds))
    assert eq(ta(x*C),cw(ul.conjugate()*Em,cs)*C+C*cw(vl.conjugate()*Em,ds));ncar+=4
# Native hard roots of unity +/-i,-1; q includes exact ties, very small and near-degenerate gaps.
narcs=0; nsquare=0
for n in (8,12,16):
    for t0 in range(2,min(n//2,5)):
        for phase in (-1,I,-I):
            for q in map(lambda x:Q(*x),[(1,1),(1,101),(1,3),(1,2),(8,9),(999,1000)]):
                v=sum((phase**t*q**t for t in range(t0,n-t0+1)),S.Integer(0)).expand(complex=True)
                vr=sum((phase**t*q**(n-t) for t in range(t0,n-t0+1)),S.Integer(0)).expand(complex=True)
                den=(1-phase*q)*(1-phase.conjugate()*q)
                assert S.expand(den*v*v.conjugate())<=4*q**(2*t0)
                assert S.expand(den*vr*vr.conjugate())<=4*q**(2*t0)
                narcs+=2
        vals=[Q(7,5),Q(7,5),Q(9,10),Q(1,8)]
        A=S.Matrix(4,4,lambda i,j:rng.randrange(-2,3)+I*rng.randrange(-2,3)); Ztr=sum(v**n for v in vals)
        f1=f2=0; trp=trm=0
        for i,j in product(range(4),repeat=2):
            W=vals[i]**(n-t0)*vals[j]**t0/Ztr
            p1=A[i,j]*A[i,j].conjugate();p2=A[j,i]*A[j,i].conjugate()
            trp+=W*p1; trm+=W*p2
            if vals[i]>vals[j] or (vals[i]==vals[j] and i<=j):
                f1+=W*p1;f2+=W*p2
        assert 0<=S.expand(f1)<=S.expand(trp) and 0<=S.expand(f2)<=S.expand(trm)
        nsquare+=2
# Full 4d positive-law Fourier diagonal at each hard/soft clock; dimensions native roots of 4.
# Use real translation orbit of deterministic array as positive law to avoid fake independence across momentum.
dims=(4,4,2,2); grid=list(product(*(range(i) for i in dims)));V=len(grid)
data={j:rng.randrange(-3,4) for j in grid};mu=Q(sum(data.values()),V)
d={j:v-mu for j,v in data.items()}
cov={h:sum((d[j]*d[tuple((x+y)%n for x,y,n in zip(j,h,dims))] for j in grid),S.Integer(0))/V for h in grid}
mulg=lambda k,j:sum(a*b*(4//n) for a,b,n in zip(k,j,dims))%4
ft=lambda seq,k:sum((I**mulg(k,j)*seq[j] for j in grid),S.Integer(0)).expand(complex=True)
diags={}
for k in grid:
    f=ft(d,k); diags[k]=ft(cov,k)
    assert diags[k]==(f*f.conjugate()/V).expand(complex=True);assert diags[k]>=0
nparse=0
for u in range(dims[0]):
    total=sum((v for key,v in diags.items() if key[0]==u),S.Integer(0))/(V//dims[0])
    time=sum((I**(u*t)*cov[t,0,0,0] for t in range(dims[0])),S.Integer(0)).expand(complex=True)
    assert total==time and total<=dims[0]*cov[0,0,0,0]; nparse+=2
# Finite logarithmic polynomial directional bound at singular and near-singular values:
# (B sigma L_d'(sigma^2))^2<=d, i.e. (1-(1-x)^d)^2 <= d x.
nlog=0
for deg in [1,2,4,8,16,33,75]:
    for i in range(33):
        x=F(i,32)
        lhs=(1-(1-x)**deg)**2
        assert lhs<=min(F(1),deg**2*x**2)<=deg*x
        nlog+=1
print(f"Independent R118 tail PASS: {ncharge} unprojected/compatible inter-slice spin matrix fixtures, {ncar} full Gaussian CAR/natural identities, {narcs} exact finite forward/return hard arcs, {nsquare} oriented reflected-square bounds, {len(grid)} four-dimensional PSD Fourier identities and {nparse} local-time/clock-budget checks, {nlog} uniform log-polynomial derivative bounds.")
