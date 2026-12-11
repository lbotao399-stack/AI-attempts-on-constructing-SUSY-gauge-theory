"""Exact noncommuting complex-rational finite audits; not a Wilson asymptotic solver."""
from pathlib import Path
from hashlib import sha1
from sympy import Matrix, Rational as R, I, eye, diag, zeros, cancel
ROOT=Path(__file__).resolve().parent.parent
PINS={'hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80','hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51','gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4','gauge_neutral_jets145.md':'6dd861d5d6ed5cc500a8f1f56d991f064df88a90','cartan_horizontal145.md':'7e16a535d0773e3d22df6c7a49f3956f0e7a979f','analytic_basic_frame146.md':'a360963170209b7cd96258b26b06c8113210cc82','frame_cross146.md':'add335d75ddce76e4bd5037d3cd92acc86f2c888'}
import os
paths=[ROOT/'r146_input/n1/research/november_d06_rotation_recovery_20261203',ROOT/'r146_packet',Path(__file__).resolve().parent]
if 'D06_INPUT_LANE' in os.environ: paths.insert(0,Path(os.environ['D06_INPUT_LANE']))
for name,pin in PINS.items():
    raw=next(p/name for p in paths if (p/name).is_file()).read_bytes()
    assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==pin, name
print('7 frozen original blobs checked')
def red(x): return x.applyfunc(cancel)
def eq(a,b): assert red(a-b)==zeros(*a.shape)
def ne(a,b): assert red(a-b)!=zeros(*a.shape)
# z enters by a rational plane rotation representing an analytic frame, not a unitary at nonreal z.
p=diag(1,1,0,0); q=eye(4)-p
for z,k in [(R(1,7),R(1,3)),(I/8, 2+I),(R(-2,11),1+3*I),(R(3,13),10**4+2*I)]:
    co=(1-z*z)/(1+z*z); si=2*z/(1+z*z)
    U=Matrix([[co,0,0,-si],[0,1,0,0],[0,0,1,0],[si,0,0,co]])
    eq(U.T*U,eye(4))
    pen=diag(0,0,0,7)
    physical=diag(1,2,4,8)+z*Matrix([[1,1,2,-1],[1,3,1,2],[2,1,1,1],[-1,2,1,-1]])
    H=red(physical+U*pen*U.T)
    W=U[:,:2]
    eq((U*pen*U.T)*W,zeros(4,2))
    h=red(U.T*H*U)
    f=Matrix([1+z,2-z,2*z-1,3]); v=red(U.T*f)
    F=red((h+k*eye(4)).inv()); S=red((h+k*p).inv())
    eq(v.T*F*v, f.T*(H+k*eye(4)).inv()*f)
    eq(F, S-k*S*q*S+k*k*S*q*F*q*S)
    C=red(h[2:,2:].inv()); B=h[:2,2:]; d=h[2:,:2]; e=red(h[:2,:2]-B*C*d)
    vh=v[2:,:]; u=red(v[:2,:]-B*C*vh); den=red((e+k*eye(2)).inv())
    eq((S*v)[2:,:], C*vh-C*d*den*u)
    ne(v.T*S*q*S*v,zeros(1))
    # Independent direct trial via an explicitly rectangular affine static lift.
    J=eye(2).col_join(-C*d); l=zeros(2,1).col_join(C*vh)
    M=red(J.T*J); E0=red(J.T*h*J); eq(e,E0)
    g=red(-J.T*l); K=red((e+k*M).inv())
    y=red(K*(u+k*g)); x=red(J*y+l)
    r=red(v-(h+k*eye(4))*x)
    eq(J.T*r,zeros(2,1)); eq(r[2:,:],-k*x[2:,:])
    trial=red(v.T*x+x.T*v-x.T*(h+k*eye(4))*x)
    eq(v.T*F*v-trial,r.T*F*r)
    eq(trial,vh.T*C*vh-k*l.T*l+(u+k*g).T*K*(u+k*g))
    t=red(M.inv()*g); w=red(u-e*t)
    eq(trial,w.T*K*w+vh.T*C*vh+u.T*t+t.T*u-t.T*e*t+k*(t.T*M*t-l.T*l))
    ne(w,u)
    ne(M,eye(2))
    if z==I/8: ne(U.conjugate().T*U,eye(4))
print('4 rational/complex twists including large frequency: similarity, 2-resolvent contact ordering, affine stationary residual, Gram completion and dressed-source guards checked')
def ds(a):
    s=sum(x*x for x in a)
    return [x*x-R(s,4) for x in a]
qa=sum(x*x for x in ds([2,0,0,0]));qd=sum(x*x for x in ds([1,1,1,1]))
assert (qa,qd)==(12,0)
# Positive time-series leading moment of two noncommuting ordered high excursions
# for the actual finite heat comparator integrated to T, irrespective of l,h.
assert qa/6-qd/6==2
print('finite neutral quartic: axial 12, diagonal 0, integrated-heat leading T³ contrast 2b²; no original-law anisotropy inference')
