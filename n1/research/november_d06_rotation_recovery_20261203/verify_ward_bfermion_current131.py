"""R131 independently replayable finite signs, Gaussian source, contacts and norms."""
from pathlib import Path
from random import Random
from itertools import product
from fractions import Fraction as Q
from math import factorial
import hashlib
import sympy as S
here=Path(__file__).resolve().parent
root=here.parent
pins={
'r130_research/ward_second_score130.md':'9162b6e81279cf8e0eb2839332e5d56167f87305',
'r130_research/ward_middle130.md':'b6ca08c85fc6c1f1f176ff1a3c1942412d842b9f',
'r128_leads/flat_replay/all_slab_majorana_transfer.md':'e43f6139774cd87ca54f764fa8f9705667c8726c',
'r128_leads/flat_replay/source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5',
'r117_research/sandwich117.md':'e91501096e72978cbbaed5c09857360d7c7a5d45',
'r117_research/sandwich_review117.md':'615a90896c0123fc50f5932cb826fd5c0d5b7884',
'r116_research/hessian_candidate116.md':'08adb4dee4839c4e14df91edc954df05e4445e87',
'r116_research/hessian_review116.md':'c147edb2c9ff30a8219b5576d62bcee8493f8dfa',
'r129_research/ward_residual129.md':'e20bacc705c5302dfc4cd4165ab1fa3275c0736e',
'r129_research/ward_residual_review129.md':'5e022d592d112b6ec5efe456c3f2ea82b8cc6836',
'r127_research/ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be'}
for p,h in pins.items():
    name=Path(p).name
    candidates=[here/name,root/p]
    if name=='all_slab_majorana_transfer.md':
        candidates.append(here.parents[2]/'n1/research/continuum_20261124/all_slab_majorana_transfer.md')
    elif name=='source_transfer_theorem.md':
        candidates.append(here.parents[2]/'archive/dormant_routes/native_25_26/stage25_20261124/source_transfer_theorem.md')
    path=next(x for x in candidates if x.is_file())
    b=path.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,p
rng=Random(131207)
mat=lambda n:S.Matrix(n,n,[rng.randrange(-3,4) for i in range(n*n)])
eye=S.eye
kron=S.kronecker_product
# Original normalized SU(2) link quaternion generator, directed kernel ratio.
def mul(a,b):
    w,x,y,z=a;v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def iv(a):return(a[0],-a[1],-a[2],-a[3])
pool=[(Q(1),Q(0),Q(0),Q(0)),(Q(1,2),Q(1,2),Q(1,2),Q(1,2)),
      (Q(3,5),Q(4,5),0,0),(Q(-3,5),0,Q(4,5),0),(Q(0),0,0,1)]
Etests=0
for g,h,a in product(pool,pool,range(3)):
    p=mul(h,iv(g))
    gen=tuple(Q(1,2) if i==a+1 else Q(0) for i in range(4))
    later=mul(gen,p)[0]
    assert -4*later==2*p[a+1] # exact original f^a coefficient
    Etests+=1

# Exact noncommuting raw-operator chronological signs and actual shared K.
contacts=0
for i in range(32):
    Dx=kron(mat(2),eye(2));Dy=kron(eye(2),mat(2));assert Dx*Dy==Dy*Dx
    W=mat(4);V=mat(4)
    K1=eye(4)+2*Dx-Dy;K2=eye(4)+Dx*Dy;K3=eye(4)-Dx+Dy
    # -W action derivative and B=(future-past)/2; leave common 2/beta out.
    B=K1*(Dx*W-W*Dx)*K2
    assert B==(-K1*W*K2*Dx)-(-K1*Dx*W*K2)
    # Same center: original joint coherent action/two independent derivative insertion W.
    joint=K1*(W*Dx*Dy-Dx*W*Dy-Dy*W*Dx+Dx*Dy*W)*K2
    assert joint==K1*(Dx*(Dy*W-W*Dy)-(Dy*W-W*Dy)*Dx)*K2
    # Adjacent centers: four B future/past pairs; two ratio derivatives may share K2.
    FF=K1*W*K2*Dx*V*K3*Dy
    FP=K1*W*K2*Dx*Dy*V*K3
    PF=K1*Dx*W*K2*V*K3*Dy
    PP=K1*Dx*W*K2*Dy*V*K3
    assert FF-FP-PF+PP==K1*(Dx*W-W*Dx)*K2*(Dy*V-V*Dy)*K3
    contacts+=1

# Literal finite Berezin derivative signs, not a quotient or determinant root.
# The two directions act on arbitrary two-entry link-local bilinear coefficients;
# they may share a Grassmann endpoint, and nilpotent overlap is retained.
x,y=S.symbols('x y')
def gm(A,B):
    r={}
    for a,u in A.items():
        for b,v in B.items():
            if a&b:continue
            s=sum((b&((1<<i)-1)).bit_count() for i in range(6) if a>>i&1)
            r[a|b]=r.get(a|b,0)+(-1)**s*u*v
    return {k:S.expand(v) for k,v in r.items() if v!=0}
def ga(A,B):
    r=dict(A)
    for k,v in B.items():r[k]=S.expand(r.get(k,0)+v)
    return {k:v for k,v in r.items() if v!=0}
def gs(A,c):return {k:S.expand(c*v) for k,v in A.items() if c*v!=0}
def gd(A,t):return {k:S.diff(v,t) for k,v in A.items() if S.diff(v,t)!=0}
def gexp(A):
    r={0:S.Integer(1)};p=r
    for n in range(1,4):
        p=gm(p,A);r=ga(r,gs(p,S.Rational(1,factorial(n))))
    return r
gauss=0
for i in range(12):
    base={(1<<j)|(1<<k):S.Integer(rng.randrange(-3,4))
          for j in range(6) for k in range(j+1,6)}
    A={3:S.Integer(1),12:S.Integer(i+1)} # disjoint raw directions share endpoint at bit 1
    B={6:S.Integer(2),48:S.Integer(i+2)}
    E=gexp(gs(ga(base,ga(gs(A,x),gs(B,y))),-1))
    assert gd(E,x)==gs(gm(A,E),-1)
    assert gd(gd(E,x),y)==gm(gm(A,B),E)
    gauss+=1

# Same-center contact (3), actual noncommuting jet coefficients evaluated at 0.
jets=0
for i in range(40):
    F0,Fx,Fxx,Fy,Fyy,Fxy,Fxyy,Fxxy,Fxxyy=(mat(2) for j in range(9))
    while F0.det()==0:F0=mat(2)
    I=F0.inv(); m,n=[rng.randrange(-5,6) for j in range(2)]
    Ix=-I*Fx*I;Ixx=2*I*Fx*I*Fx*I-I*Fxx*I
    VX=(Fxx+m*Fx)*I; MX=Fx*I
    NY=Fyy+n*Fy; NYx=Fxyy+n*Fxy;NYxx=Fxxyy+n*Fxxy
    VY=NY*I; VYx=NYx*I+NY*Ix;VYxx=NYxx*I+2*NYx*Ix+NY*Ixx
    true=(Fxxyy+m*Fxyy+n*Fxxy+m*n*Fxy)*I
    assert true==VY*VX+VYxx+m*VYx+2*VYx*MX
    jets+=1
# Exact bounded-gap conversion and rational hard ratio guard.
guards=0
for q,C,z,t in product([Q(1,100),Q(1,4),Q(1,2),Q(9,10),Q(99,100)],(1,2,5),(Q(1,10),Q(1),Q(4)),[Q(1,3),Q(1)]):
    h=C*(1-q)*t
    assert h*h*((1-q)**2+q*z)<=C*C*(1+z)*(1-q)**2
    guards+=1
print(f'PASS {len(pins)} pins; {Etests} actual quaternion electric ratio signs; {contacts} exact noncommuting same/adjacent-center chronological identities; {gauss} finite Berezin undivided source signs; {jets} noncommuting Hessian relative contact jets; {guards} oscillator ratio guards')
