"""Independent exact audits only: source pins, SU(2) weighted Cartan operator, torus lifts,
Fourier-normalized curl sign, irreducible same-slot correction, and site-coercivity prices.
Pass optional directory containing pinned files; with no arg use local R134–145 packets."""
import sys
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product
import sympy as s
ROOT=Path(__file__).resolve().parent.parent
pins={
(134,'clip_entropy134.md'):'910b34a068585baa255d1135b4571d86ac7204f4',
(138,'shell138.md'):'6bf754a651082b9ff57b44d850b4f1259549b767',
(139,'hodge139.md'):'7951a9720f66e1c92a2437038609ba90fe35262b',
(140,'hodge140.md'):'14ef665f9fa9043de0063f0fdf6adea6184abf99',
(141,'hodge141.md'):'eea11f616385cf6e5717621754a39960232c3547',
(141,'hodge_split141.md'):'e2508aa9cb796b5814513d84c1e1ade6c1736f31',
(142,'hodge_static142.md'):'8c3c379bef44cd5e3f5e801d45583a260f5b7e80',
(143,'gauss_ward143.md'):'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4',
(144,'low_horizontal144.md'):'3390c390214f11404eaee6e39cdd95004bf2d95b',
(145,'gauge_neutral_jets145.md'):'6dd861d5d6ed5cc500a8f1f56d991f064df88a90',
(145,'cartan_horizontal145.md'):'7e16a535d0773e3d22df6c7a49f3956f0e7a979f'}
for (r,name),h in pins.items():
    p=(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/f'r{r}_research') / name
    b=p.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,name
# E_i = left invariant vector evaluated at q via q exp(t i), [E_i,E_j]=2 eps_ijk E_k.
q=s.symbols('p0:4'); axes=s.eye(3); R=s.Rational
def qm(x,y):
 a=s.Matrix(x[1:]); b=s.Matrix(y[1:]); return [x[0]*y[0]-a.dot(b),*(x[0]*b+y[0]*a+a.cross(b))]
basis=[[0,*axes[:,i]] for i in range(3)]; fld=[qm(q,unit) for unit in basis]
def E(i,f): return s.expand(sum(c*s.diff(f,u) for c,u in zip(fld[i],q)))
def c(i,j,k): return 2*s.LeviCivita(i,j,k)
pts=[(1,0,0,0),(0,1,0,0),(R(1,2),)*4,(R(3,5),0,-R(4,5),0),
     tuple(R(a,15) for a in (2,-4,6,13))]
assert all(sum(a*a for a in pt)==1 for pt in pts)
y=[1+q[1]*q[3]-q[0], q[2]**2+q[3]+2*q[0], q[1]**2-q[0]*q[3]+q[2]]
A=s.Matrix(3,3,lambda i,j:E(i,y[j])-E(j,y[i])-sum(c(i,j,k)*y[k] for k in range(3)))
ncart=nnon=0
for mode in ('source','target','diagonal'):
 # A single-link test of both endpoints; full nonconstant density only for diagonal conjugation.
 L=(2*q[0]+3*q[0]**2) if mode=='diagonal' else 0
 g=[E(i,L) for i in range(3)]
 delta=-sum(E(i,y[i])+g[i]*y[i] for i in range(3))
 H1=[s.expand(E(j,delta)-sum(E(i,A[i,j])+g[i]*A[i,j]
        -sum(c(i,j,k)*A[i,k]/2 for k in range(3)) for i in range(3))) for j in range(3)]
 for k,e in enumerate(basis):
    r=s.Matrix(qm(qm([q[0],*[-x for x in q[1:]]],e),q)[1:]) if mode!='target' else s.zeros(3,1)
    t=axes[:,k] if mode!='source' else s.zeros(3,1)
    X=r-t; mark=X.dot(s.Matrix(y))
    H0=-sum(E(i,E(i,mark))+g[i]*E(i,mark) for i in range(3))
    curv=sum(A[i,j]*sum(c(i,j,m)*(r+t)[m] for m in range(3)) for i in range(3) for j in range(i+1,3))
    err=s.expand(X.dot(s.Matrix(H1))-H0-curv)
    for pt in pts:
        sub=dict(zip(q,pt))
        assert err.subs(sub)==0,(mode,k,pt)
        nnon+=int(curv.subs(sub)!=0); ncart+=1
assert nnon>0
# Shortest lifts, mixed-frame torus action and true first several Hessian moments; no all-grid off-shell claim.
def lift(z,n):return (z+n//2)%n-n//2
ncore=nwrap=ndegr=0
for n in (9,10,13,16,25,32):
 for x,y,z in product(range(n),repeat=3):
    a,b,r=lift(z-y,n),lift(z-x,n),lift(x-y,n)
    if max(abs(a),abs(b))*9<n:
        assert a-b==r;ncore+=1
        for j in range(1,5):
            assert a**j-b**j==r*sum(a**(j-1-i)*b**i for i in range(j))
    else:
        nwrap+=int(a-b!=r)
 for z in range(n):
    chi=lambda e:abs(lift(e-z,n))
    for e in range(n):
      for d in (-2,-1,0,1,2):
        assert abs(chi((e+d)%n)-chi(e))<=abs(d); ndegr+=1
assert nwrap>0
# Nontrivial complex phases, source normalization in 4d V=n^4, true mesh; artificial Hess tensor crosses seam.
n=4; root=s.I
def hs(z,x,y):return 1+(x+y-2*z)%n+((x-z)*(y-z))%n
ngrid=0
for j,x,y in product(range(n),repeat=3):
 norm=F(1,n*n)
 for e in (x,y):
    raw=sum(root**(j*z)*hs(z,x,y)*norm for z in range(n))
    local=root**(j*e)*sum(root**(j*lift(z-e,n))*hs(z,x,y)*norm for z in range(n))
    assert s.expand(raw-local)==0;ngrid+=1
# Exact real energy model of the two contributions Γ_s^-1, not a proof of pin probabilistic bound.
# β=b^6, L=l^3 (formal independent parameters); ell^2=β l^4, A=β^4 l^12.
for b,l in product(range(2,9),repeat=2):
 beta=b**6; A=beta**4*l**12; ell2=beta*l**4; gamma=beta**3*l**8
 assert F(gamma, beta*ell2**2)==1
 assert 1 <= F(gamma*(beta+ell2),A) <=2
 assert F(beta**2,ell2**4)<F(1,2)
print(f'PASS {len(pins)} genuine Git blobs; {ncart} exact non-Abelian operator identities ({nnon} nonzero curvature terms); {ncore} lift cores, {nwrap} genuine wrap guards, {ndegr} mask-degree checks, {ngrid} phase/normalization checks, 49 site-scale balances. Finite checks only.')
