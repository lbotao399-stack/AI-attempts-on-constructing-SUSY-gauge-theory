"""Independent finite exact checks of one high-frequency retardation insertion, not Wilson data."""
from fractions import Fraction as Fr
from pathlib import Path
from hashlib import sha1
from math import factorial
from itertools import product
import sympy as s
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
pins={'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
      'hodge_split141.md':'e2508aa9cb796b5814513d84c1e1ade6c1736f31',
      'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99',
      'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
      'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
      'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for f,h in pins.items():
    path=next(p for p in (here/f,here.parent/'r142_leads/replay_repo'/scope/f,here.parent/'r141_leads/replay_repo'/scope/f) if p.exists())
    data=path.read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+bytes([0])+data).hexdigest()==h
E=s.eye(3); I=s.I
def norm(A): return A.applyfunc(s.expand_complex)
def eq(A,B): return norm(A-B).is_zero_matrix
n=0; wrongsign=0; wrongrow=0
for seed,psize,xi,zeta in [(1,1,s.Rational(1,3),1+I),(2,2,s.Rational(1,11)+I/19,-1+2*I),
     (5,1,-I/8,2-I),(7,2,-s.Rational(2,13),s.Rational(2,3))]:
    h=s.diag(s.Rational(1,9),2,7)
    X=s.Matrix([[seed%3,1+I,-2*I],[1-I,seed%2,I],[2*I,-I,seed+1]])
    Y=s.Matrix([[3,-2,1+I],[-2,0,seed-I],[1-I,seed+I,-1]])
    a=norm(h+xi*X+xi**2*Y)
    p=s.diag(*[int(k<psize) for k in range(3)]); q=E-p
    v0=s.Matrix([1,seed+I,2-I]); v1=s.Matrix([3-2*I,2,seed])
    # holomorphic left row uses xi, not conjugate(xi), even for nonreal xi
    v=norm(v0+xi*v1); l=norm(v0.H+xi*v1.H)
    f=norm((a+zeta*E).inv()); ss=norm((a+zeta*p).inv())
    assert eq(f,ss-zeta*ss*q*ss+zeta**2*ss*q*f*q*ss)
    # Walk through the actual block solve, including non-adjoint high/low rows.
    lo=list(range(psize)); hi=list(range(psize,3))
    b=a.extract(lo,hi); d=a.extract(hi,lo); c=norm(a.extract(hi,hi).inv())
    he=norm(a.extract(lo,lo)-b*c*d)
    k=norm((he+zeta*s.eye(psize)).inv()); vh=v.extract(hi,[0]); vl=l.extract([0],hi)
    u=norm(v.extract(lo,[0])-b*c*vh); ul=norm(l.extract([0],lo)-vl*c*d)
    right=norm(c*vh-c*d*k*u); left=norm(vl*c-ul*k*b*c)
    assert eq((ss*v).extract(hi,[0]),right) and eq((l*ss).extract([0],hi),left)
    needed=norm(-vl*c*c*vh+vl*c*c*d*k*u+ul*k*b*c*c*vh-ul*k*b*c*c*d*k*u)
    assert eq(-l*ss*q*ss*v,needed)
    assert eq(left*right,-needed)
    assert eq(l*(f-ss+zeta*ss*q*ss)*v,zeta**2*left*f.extract(hi,hi)*right)
    wrongsign+=int(not eq(-l*ss*q*ss*v,needed+2*ul*k*b*c*c*d*k*u))
    wrongrow+=int(not eq(l*ss*q*ss*v,v.H*ss*q*ss*v))
    n+=6
assert wrongsign==4 and wrongrow>=2
# Check the low KGK convolution order vs actual derivative in every noncommuting matrix monomial
# through heat-time degree 8. Separately confirms the sign in (3) including degenerate spectrum.
tot=0
for h,y in [(s.Matrix([[1,2],[2,5]]),s.Matrix([[2,1],[1,7]])),(2*s.eye(2),s.Matrix([[1,3],[2,0]]))]:
    dh=s.zeros(2)
    for m in range(1,9):
        dh=dh*h+h**(m-1)*y
        integ=s.zeros(2)
        for k in range(m):
            j=m-1-k
            # integrate (T-x)^k x^j on [0,T], exact beta coefficient
            beta=s.Rational(factorial(k)*factorial(j),factorial(m))
            integ+=(-1)**(k+j)*beta/(factorial(k)*factorial(j))*h**k*y*h**j
        assert eq(-(-1)**m*dh/factorial(m),integ)
        tot+=1
ex=0
for eta,eps,cal in product([Fr(1,1000),Fr(1,13),Fr(1)],[Fr(1,50),Fr(1,2),Fr(2)],[Fr(1),Fr(1,2)]):
    assert 8-6-2*(1+eps)==-2*eps<0
    assert 8+Fr(15,16)-2*(6+Fr(15,32)+2*eta+eps)==-4-4*eta-2*eps<0
    assert -(6+Fr(15,32)+2*eta)+(6+Fr(15,32)+2*eta+eps)==eps>0
    assert (-Fr(2,3)+Fr(1,2))*cal==-cal/6<0
    ex+=4
print(f'PASS {len(pins)} immutable pins; {n} exact complex noncommuting resolvent/high-block pair identities; {wrongsign} wrong-contact, {wrongrow} wrong-dual controls; {tot} ordered heat convolution coefficients; {ex} scale and early-clock checks.')
