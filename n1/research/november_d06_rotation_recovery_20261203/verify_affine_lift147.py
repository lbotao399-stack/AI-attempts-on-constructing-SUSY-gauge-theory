"""Exact actual-source pin checks and noncommuting two-low/two-high affine Galerkin
checks. Rational + Gaussian-rational arithmetic; finite algebra only, no spectral evidence."""
import sys, hashlib
from pathlib import Path
from sympy import Matrix, I, Rational as R, eye, zeros, cancel, expand_complex
HERE=Path(__file__).resolve().parent; top=HERE.parent
if len(sys.argv)>1: source=Path(sys.argv[1])
else: source=top/'r146_input/n1/research/november_d06_rotation_recovery_20261203'
pins={'hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80','hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51','gauge_neutral_jets145.md':'6dd861d5d6ed5cc500a8f1f56d991f064df88a90','cartan_horizontal145.md':'7e16a535d0773e3d22df6c7a49f3956f0e7a979f','analytic_basic_frame146.md':'a360963170209b7cd96258b26b06c8113210cc82'}
for name,sha in pins.items():
    f=source/name
    if not f.exists() and len(sys.argv)==1 and name=='analytic_basic_frame146.md': f=top/'r146_packet'/name
    data=f.read_bytes(); assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha,(name,sha)
def simp(X): return X.applyfunc(lambda x: cancel(expand_complex(x)))
def eq(X,Y): assert simp(X-Y)==zeros(*X.shape),(X,Y)
def ne(X,Y): assert simp(X-Y)!=zeros(*X.shape)
def ev(X,z):return simp(X.subs({}))
E=eye(2); O=zeros(2)
H0=Matrix([[2,1,0,0],[1,3,0,0],[0,0,9,1],[0,0,1,8]])
fixtures=0; guards=0
for x in [R(1,4),-R(2,7),I/3]:
    c=(1-x*x)/(1+x*x); s=2*x/(1+x*x)
    U=Matrix([[c,0,s,0],[0,1,0,0],[-s,0,c,0],[0,0,0,1]])
    eq(U.T*U,eye(4)); H=simp(U.T*H0*U); Hll,B,D,Ch=H[:2,:2],H[:2,2:],H[2:,:2],H[2:,2:]
    C=simp(Ch.inv()); J=E.col_join(-C*D); JL=E.row_join(-B*C); M=simp(JL*J); Gm=simp(M.inv()); He=simp(Hll-B*C*D)
    eq(JL*H*J,He); ne(M*He,He*M)
    v=simp(U.T*Matrix([1+x,2-x,3,-2+x])); vl=simp(Matrix([[2-x,1+x,-2,1]])*U)
    l=zeros(2,1).col_join(C*v[2:,:]); ld=zeros(1,2).row_join(vl[:,2:]*C)
    u,ud,e,ed=map(simp,(JL*v,vl*J,-JL*l,-ld*J)); w=simp(u-He*Gm*e); wd=simp(ud-ed*Gm*He)
    c0=simp(vl[:,2:]*C*v[2:,:]); zp=simp(ed*Gm*e-ld*l); cp=simp(c0+ud*Gm*e+ed*Gm*u-ed*Gm*He*Gm*e)
    for z in [R(1,3),-5+7*I,4096*I]:
        Af=simp(H+z*eye(4)); F=simp(Af.inv()); G=simp((He+z*M).inv())
        X=simp(l+J*G*(u+z*e)); L=simp(ld+(ud+z*ed)*G*JL)
        r=simp(v-Af*X); rd=simp(vl-L*Af)
        eq(JL*r,zeros(2,1)); eq(rd*J,zeros(1,2))
        eq(r[2:,:],-z*X[2:,:]); eq(r[:2,:],B*C*r[2:,:])
        approx=simp(c0-z*ld*l+(ud+z*ed)*G*(u+z*e)); true=simp(vl*F*v)
        eq(approx,cp+z*zp+wd*G*w); eq(true-approx,rd*F*r)
        ne(wd*G*w,ud*G*u); ne(rd*F*r,zeros(1)); ne(approx,c0+ud*(He+z*E).inv()*u)
        fixtures+=1; guards+=3
# A cut across time-dependent bases does NOT cancel the nominal static high read.
H=Matrix.diag(1,3); v=Matrix([1,2])
def contact(rot):
  a,b=rot
  j=Matrix([-b,a]); return (v.T*j)[0]**2/(j.T*H*j)[0]
assert contact((1,0))!=contact((R(3,5),R(4,5)))
print(f'R147: {len(pins)} original pins, {fixtures} moving noncommuting Gaussian-rational pencil systems, {guards} omission/exactness counterguards and 1 mismatched-clock contact guard; algebra only.')
