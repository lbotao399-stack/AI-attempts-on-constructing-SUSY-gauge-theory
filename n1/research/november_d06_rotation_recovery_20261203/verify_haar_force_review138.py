"""Independent native-source and finite Haar-force review.
No finite fixture is substituted for the original Wilson integral."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product
import sympy as S

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
roots=(here,*here.parents,here.parent/'r137_leads/replay_repo')
pins={
'electric_candidate115.md':'7fdc2384262321fa4505acdc919eee24a08baf0c',
'physical_tangent135.md':'5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
'sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
'original_electric_spin_exponential_moments.md':'e51c0833e60f793290b59e3047ee3a8de7168916',
'electric_fsum_lead113.md':'1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
'haar_ball_wilson_graphs.md':'be4e1b97b58210697fd03a5f1034b26dd486e17d',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
'n1/research/continuum_20261124/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
}
for p,h in pins.items():
    ps=(p,scope/p)
    assert any(sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
               for r in roots for q in ps if (v:=r/q).is_file() for b in (v.read_bytes(),)),p
def qm(u,v):
    t,a,b,c=u; s,x,y,z=v
    return (t*s-a*x-b*y-c*z,t*x+s*a+b*z-c*y,t*y+s*b+c*x-a*z,t*z+s*c+a*y-b*x)
def inv(u):return (u[0],-u[1],-u[2],-u[3])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def u(v):
    rr=sum(x*x for x in v)
    return tuple([F(1-rr,1+rr)]+[F(2*x,1+rr) for x in v])
q=[u(t) for t in ((0,0,0),(1,0,0),(0,2,0),(1,1,1),(2,0,-1),(-1,1,0),(1,2,3))]
nrect=0
for u0,ut,x,y in product(q[:4],q[3:],q[:4],q[2:5]):
    Lx=qm(x,y); Ly=qm(y,q[5]); gx0=q[4]; gy0=q[6]
    gx=qm(gx0,Lx); gy=qm(gy0,Ly)
    v0=qm(qm(gx0,u0),inv(gy0)); vt=qm(qm(gx,ut),inv(gy))
    assert dot(v0,vt)==qm(qm(qm(u0,Ly),inv(ut)),inv(Lx))[0]
    nrect+=1

# A non-symmetric, matrix-valued site Cholesky J commuting with M,
# but not with the electric k. Tests all adjoints rather than J=J*.
I=S.eye(2); Z=S.zeros(4); nbridge=0
u0=q[3];u1=q[5]
M=[S.diag(*([u0[a]]*2+[u1[a]]*2)) for a in range(4)]
assert sum((m*m for m in M),Z)==S.eye(4)
for a,b in product((2,3,4),(S.Rational(1,3),S.Rational(2,3))):
    k=S.kronecker_product(S.Matrix([[a,b],[b,a]]),I)
    K=k*k
    J=S.diag(S.Matrix([[1,a],[0,2]]),S.Matrix([[3,0],[b,1]]))
    assert J!=J.T and J*k!=k*J
    Y=J.T*k; X=Y.T*Y; T=Y*Y.T
    B=sum((m*K*m for m in M),Z); be=K.inv()*B
    assert be*K==K*be
    assert Y.T*sum((m*T*m for m in M),Z)*Y==X*be*X
    for m in M:
        D=(k.inv()*m*k-k*m*k.inv())/2
        assert D.T==-D and m*T-T*m==2*Y*D*Y.T
        nbridge+=1

# Exact scalar spectral law diagnostics: normalized probability,
# positive q moment and inverse moment; (6b) must pay both tails.
nd=0; nr=0
for a,b,c in product((F(1,100),F(1,25),F(1,4)),(F(1,2),F(3,4),F(4,5)),(F(4,3),F(3,2),F(2))):
    xs=(a,b,F(1),c); ws=(F(1,10),F(2,10),F(5,10),F(2,10))
    avg=lambda fun:sum(w*fun(q0) for w,q0 in zip(ws,xs))
    disp=avg(lambda x:(1-x)**2/x); Ep=avg(lambda x:x); Em=avg(lambda x:1/x)
    assert disp==Ep+Em-2
    assert Em-1==(1-Ep)+disp
    positive=avg(lambda x:max(F(0),1/x-1))
    tail=avg(lambda x:F(x>1))
    assert positive<=1-Ep+disp+tail
    assert tail<=avg(lambda x:x**6)
    nd+=1
    for r in (F(2),F(3),F(10),F(100)):
        p=avg(lambda x:F(x<F(1,r)))
        assert p*(r+1/r-2)<=disp; nr+=1
# Small deficit in E q alone does not bound inverse moment.
for beta in (10,20,50):
    eps=F(1,beta)
    q0=eps**4
    avgq=(1-eps)+eps*q0
    avgi=(1-eps)+eps/q0
    assert 1-avgq<=eps and avgi>=beta**3
print(f'OK: {len(pins)} actual pins; {nrect} exact two-frame rectangle identities; {nbridge} non-selfadjoint Cholesky bridges; {nd} positive law dispersion identities; {nr} deep-tail prices; 3 false-mean-only controls.')
