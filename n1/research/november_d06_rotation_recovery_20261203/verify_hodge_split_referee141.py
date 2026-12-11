"""Independent split-current exact arithmetic, spectral and ordered-adjoint guards.
No Wilson spectrum is approximated here."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product
from sympy import symbols, exp, diff, limit, oo, simplify, Matrix, I, Rational as Q, eye

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
src=here if here.name==scope.name else here.parent/'r141_leads/replay_repo'/scope
pins={'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
      'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
      'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
      'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99',
      'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
      'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for n,h in pins.items():
    b=(src/n).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n
u=symbols('u',nonnegative=True)
lam=symbols('lam',positive=True)
# Explicit scalar antiderivatives; weighted moment is 1/4 exactly, *not*
# assuming H has a uniform positive first eigenvalue.
P=-exp(-2*u*lam)/2
Qw=-(2*lam*u+1)*exp(-2*u*lam)/4
Qe=-lam*exp(-2*u*lam)/2
for p,f,target in ((P,lam*exp(-2*u*lam),Q(1,2)),
                   (Qw,u*lam**2*exp(-2*u*lam),Q(1,4)),
                   (Qe,lam**2*exp(-2*u*lam),lam/2)):
    assert simplify(diff(p,u)-f)==0
    assert simplify(limit(p,u,oo)-p.subs(u,0)-target)==0
# Reversal of actual operator order is an adjoint-conjugate, including
# complex shifted phases. Different positive times need not commute
# with the marked vertices. Polynomial Hermitian E fixtures only.
H=Matrix([[4,1,0],[1,3,-1],[0,-1,2]])
A=Matrix([[2,I,1],[-I,0,2],[1,2,-1]])
B=Matrix([[3,2*I,0],[-2*I,0,1],[0,1,4]])
v=Matrix([1+I,2-I,3])
assert A==A.H and B==B.H and A*H!=H*A and A*B!=B*A
Ee=lambda x: eye(3)-x*H+x*x*H**2/2
adjoints=0
for a,b,c in product((Q(0),Q(1,7),Q(2,9)),repeat=3):
    val=(v.H*Ee(a)*A*Ee(b)*B*Ee(c)*v)[0]
    rev=(v.H*Ee(c)*B*Ee(b)*A*Ee(a)*v)[0]
    assert simplify(val-rev.conjugate())==0
    adjoints+=1
def add(*vs): return tuple(map(sum,zip(*vs)))
def s(k,v): return tuple(k*x for x in v)
# Coordinates (a-exponent, beta-exponent), omit explicit harmless log(beta).
# beta log N has exponent 2. Split A~R² Lβ² brings sqrt(A)~R not sqrt(beta)R.
aa=(1,0);be=(0,1);r0=(-F(2,3),-F(15,96));rr=(0,2);mm=(0,F(15,16));nninv=(1,0) # use 1/N = O(a) for fixed P or joint
prices=0
for eta in (F(1,200),F(1,50),F(1,4)):
    r=add(r0,(0,-eta))
    t=add(s(2,r),s(-2,be),s(-2,rr))
    pref=add(s(2,aa),s(4,rr),s(F(3,2),t))
    assert pref==(0,-F(47,32)-3*eta)
    assert add(pref,mm)==(0,-F(17,32)-3*eta)
    assert add(pref,s(F(1,2),mm))==(0,-1-3*eta)
    assert add(pref,mm,s(F(1,2),be))==(0,-F(1,32)-3*eta)
    assert add(s(2,aa),s(5,rr),s(2,t),mm,nninv)[0]==F(1,3)
    prices+=1
print(f'{len(pins)} immutable inputs, 3 exact spectral antiderivative identities, {adjoints} noncommuting ordered-adjoint fixtures, {prices*5} rational split-current price checks')
