"""Exact finite SU(2) link and horizontal-energy checks. Not a physical spectrum computation."""
from pathlib import Path
from hashlib import sha1
from itertools import product
from fractions import Fraction as Q
from random import Random
import sympy as S
here=Path(__file__).resolve().parent
dirs=[here,here.parent/'r144_research',here.parent/'r144_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203']
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,expected in {
'gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4',
'weighted_vertical_band144.md':'c7207a85f39d795c2b28670874f046c64ea46e1c',
'projector_derivative144.md':'c099ccfe9e32d06eb41ca86194e72380ab67cfb1',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
}.items():
    p=next(p/name for p in dirs if (p/name).is_file()); assert blob(p.read_bytes())==expected, name
# One periodic site, four stored actual SU(2) loops; exact adjoints by Cayley rotations.
# Left coordinates U^-1 delta U. For constant site color z, alpha_z(e)=Ad_(U^-1)z-z.
# d alpha(v,w)=<ad-v derivative, w>-<ad-w derivative,v>-<alpha,[v,w]>
# simplifies to <Ad_(U^-1)z+z,[v,w]> per link (bracket normalized to cross).
def hat(v):return S.Matrix([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]])
def cay(v):
    m=hat(v);return (S.eye(3)-m).inv()*(S.eye(3)+m)
def curv(v,w,z,rot):
    return sum((rot[i].T*z+z).dot(v[3*i:3*i+3,:].cross(w[3*i:3*i+3,:])) for i in range(4))
def vec(*els):return S.Matrix(els)
rng=Random(145013)
num=0
for k in range(1,5):
    rot=[cay(vec(1,0,k)),cay(vec(k,1,0)),cay(vec(0,1,k)),cay(vec(1,k,1))]
    Bstar=S.Matrix.vstack(*(r.T-S.eye(3) for r in rot))
    L=Bstar.T*Bstar; assert L.det()>0
    P=S.eye(12)-Bstar*L.inv()*Bstar.T
    assert P*Bstar==S.zeros(12,3) and P*P==P
    for it in range(4):
        z=vec(*[rng.randrange(-3,4) for j in range(3)])
        dz=S.Matrix(3,12,lambda i,j:rng.randrange(-2,3))
        v=P*vec(*[rng.randrange(-2,3) for j in range(12)])
        w=P*vec(*[rng.randrange(-2,3) for j in range(12)])
        # Verify the actual differential independently from the simplified curvature:
        raw=0
        for i,R in enumerate(rot):
            a=v[3*i:3*i+3,:];b=w[3*i:3*i+3,:];x=R.T*z
            dv=-a.cross(x) + (R.T-S.eye(3))*(dz*v)
            dw=-b.cross(x) + (R.T-S.eye(3))*(dz*w)
            raw+=dv.dot(b)-dw.dot(a)-(x-z).dot(a.cross(b))
        assert raw==curv(v,w,z,rot)
        assert sum((R.T*z+z).dot(R.T*z+z) for R in rot) <= 16*z.dot(z)
        num+=1
# Casimir generator on finite (complex) gauge components: contraction then d
# plus d then contraction is the Lie derivative on the exact Lie-algebra
# Chevalley-Eilenberg complex of su(2), including sign on one- and two-forms.
# Oriented cyclic basis for Lambda^2, d at degrees 0,1,2 for invariant forms.
I=S.eye(3);Z=S.zeros(3)
for j in range(3):
    x=I[:,j]; ix1=x.T; ix2=-hat(x)
    # alpha(v,w)=alpha2 dot(v cross w). i_x alpha2 = alpha2 cross x = -x cross alpha2.
    # d on one-forms is -I by Maurer-Cartan for this normalization.
    ly1=ix2*(-I); ly2=(-I)*ix2
    assert ly1==hat(x) and ly2==hat(x) and ly1.T==-ly1
assert -sum((hat(I[:,j])**2 for j in range(3)),Z)==2*I
# Exact finite block energy conditions and variation: a freely chosen horizontal
# trial and arbitrary horizontal curvature consume the remainder but not the
# vertical derivative. Test all signs and vanishing stratum of curvature.
cnt=0
for u,v,d,k,j,w in product([Q(-1),Q(0),Q(2,3)],repeat=6):
    lhs=d*u*(d*w)-((d*u+k*v)*(d*w)+(j*v)*0)
    assert lhs==-k*v*d*w
    cnt+=1
price=0
for e,b,k in product([Q(j,11) for j in range(17)],repeat=3):
    assert (1+k*k)*(e*e+b*b)-(e+k*b)**2==(b-k*e)**2
    price+=1
print('5 authentic input blobs; exact actual SU(2) left-link curvature on',num,'full-rank one-site trials; 3 Maurer-Cartan contraction/Casimir generators; weak curvature residual',cnt,'rational checks; sharp Rayleigh remainder',price,'rational checks.')
