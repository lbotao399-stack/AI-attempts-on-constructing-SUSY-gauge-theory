"""Exact finite guards; source pin paths local working tree or adjacent packet."""
from pathlib import Path
from hashlib import sha1
import sympy as s
from sympy import Matrix as M, I, Rational as R, eye, zeros
from random import Random
p=Path(__file__).resolve().parent
root=p.parent
old=root/'r145_lanes/input/n1/research/november_d06_rotation_recovery_20261203'
pins={'low_horizontal144.md':'3390c390214f11404eaee6e39cdd95004bf2d95b','weighted_vertical_band144.md':'c7207a85f39d795c2b28670874f046c64ea46e1c','hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51','hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80','gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4','gauge_neutral_jets145.md':'6dd861d5d6ed5cc500a8f1f56d991f064df88a90','cartan_horizontal145.md':'7e16a535d0773e3d22df6c7a49f3956f0e7a979f','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4'}
for n,v in pins.items():
    path=next((d/n for d in (p,old,root/'r145_packet') if (d/n).exists()))
    data=path.read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==v
rng=Random(146)
def mat(a,b):return M(a,b,lambda i,j:rng.randrange(-3,4))
def ck(m):assert all(s.cancel(x)==0 for x in m)
wrong=0
for j in range(10):
    X=mat(5,5); H=X.T*X+eye(5)
    B=mat(3,3); alpha=4
    Hv=H[2:,2:]+alpha*B.T*B; H[2:,2:]=Hv
    z=R(j-3,7)+R(3,5)*I; K=H+z*eye(5); G=K.inv()
    D=zeros(5); D[2:,2:]=(Hv+z*eye(3)).inv()
    D0=zeros(5); D0[2:,2:]=Hv.inv()
    f=mat(1,5)+I*mat(1,5); g=mat(5,1)+I*mat(5,1)
    L=f*(eye(5)-D*K); e=(eye(5)-K*D)*g
    ck(L[:,2:]);ck(e[2:,:]);ck(f*G*g-f*D*g-L*G*e)
    ck(D-D0+z*D*D0)
    if any(s.cancel(x)!=0 for x in (f*G*g-f*D*g-L.conjugate()*G*e)):wrong+=1
    x=mat(3,1); y=mat(1,3); r=mat(3,1); l=mat(1,3); Dv=Hv.inv()
    ck((alpha*y*B+l)*Dv*(alpha*B.T*x+r)-alpha*y*x-
       (-alpha*y*(eye(3)-alpha*B*Dv*B.T)*x+alpha*y*B*Dv*r+l*Dv*(alpha*B.T*x+r)))
    assert (eye(3)-alpha*B*Dv*B.T).is_positive_definite
assert wrong==10
assert (R(-6)-R(15,48))*R(3,2)+8+2+R(15,16)-3==-R(49,32)
assert -12+3*4-2*3==-6
print(f'{len(pins)} immutable input blobs; 10 noncommuting complex rational split, dual, retardation and contact checks; 10 wrong-dual guards; both clock exponents exact.')
# Finite Cartan/Tikhonov compatibility, without a commutation hypothesis on S,H0.
B=M([[2,1,0],[0,2,1],[0,0,2]])   # min singular >=1 by 2I plus a norm-one shift
d=M([[1,1,0],[0,2,1],[0,0,1]])
H0=s.diag(1,6,33); H1=d.T*d; C=(B*H1-H0*B)*d.inv()
for a in (8,16,32,64):
    S=H0+a*B*B.T; Hv=H1+a*B.T*B; Γ=a
    E=eye(3)-a*B*Hv.inv()*B.T; lift=a*Hv.inv()*B.T
    assert S*H0!=H0*S and (S-Γ*eye(3)).is_positive_definite
    ck(S*E-H0-C*d*lift)
    ck(E-E.T*E-lift.T*H1*lift/a)
    c2=sum(x*x for x in C)
    for j in range(1,4):
        lam=H0[j-1,j-1]
        assert ((2*lam/R(Γ)+c2*a/R(Γ**2))*eye(j)-E[:j,:j]).is_positive_definite
print('4 noncommuting site Cartan/Tikhonov matrix identities, minimizer energy, uniform site floor and 12 ordered band-quadratic bounds.')
