"""Original immutable Wilson inputs; finite tests of gauge slots, noncommuting penalties, prices."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
import sympy as s
D=Path(__file__).resolve().parent; scope='n1/research/november_d06_rotation_recovery_20261203'
pins={'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424',
'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
'hodge_split141.md':'e2508aa9cb796b5814513d84c1e1ade6c1736f31',
'hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80',
'hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51'}
for name,h in pins.items():
    b=next(p.read_bytes() for p in [D/name,D.parent/'r142_research'/name,
        D.parent/'r143_leads'/'replay_repo'/scope/name,D.parent/'r142_leads'/'replay_repo'/scope/name] if p.is_file())
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
# SU2 adjoint action: after left trivialization U^-1 delta U=Ad_U^-1 eta_x-eta_y.
# 4^2-period torus sweep, four different anchor carries, compare direct global
# contraction with the covariant star (the same identity in any dimension).
I=s.I; Z=s.Integer
Rots=[s.eye(3),s.Matrix([[0,-1,0],[1,0,0],[0,0,1]]),
      s.diag(-1,1,-1),s.Matrix([[0,1,0],[0,0,1],[1,0,0]])]
N=4; coords=list(product(range(N),repeat=2))
def sh(x,j,a):
    y=list(x); y[j]=(y[j]+a)%N
    return tuple(y)
def rot(x,j): return Rots[(x[0]+2*x[1]+3*j)%4]
def eta(x): return s.Matrix([x[0]+2*x[1]+1,x[0]**2-x[1],2-x[0]*x[1]])
def u(x,j): return s.Matrix([2+x[0]+j,1+x[1]+2*j,3+x[0]*x[1]-j])
for k in coords:
    phase=lambda x: I**((sum(a*b for a,b in zip(x,k)))%4)
    direct=sum(phase(x)*u(x,j).dot(rot(x,j).T*eta(x)-eta(sh(x,j,1))) for x in coords for j in range(2))
    star=sum(phase(x)*eta(x).dot(sum((rot(x,j)*u(x,j)-I**(-k[j])*u(sh(x,j,-1),j) for j in range(2)),s.zeros(3,1))) for x in coords)
    assert s.expand(direct-star)==0
# Source-only equality without full invariance of the horizontal space.
a=s.Matrix([1,1,0,0]); b=s.eye(4)[:,2]; c=s.Matrix([1,-1,0,0]); d=s.eye(4)[:,3]
H=s.eye(4)*4+(a*b.T+b*a.T)/3+(c*d.T+d*c.T)/2
v=a+b; V=s.Matrix([[1,-1,0,0]])
assert V*H*d!=s.zeros(1,1) and V*d==s.zeros(1,1)
assert H*V.H*V!=V.H*V*H
zlist=[1+I,-1+I,Z(3)]
def eq(a,b): return (a-b).applyfunc(s.simplify).is_zero_matrix
for p in [Z(1),I,-Z(1),-I,s.Rational(3,5)+I*s.Rational(4,5)]:
    U=s.diag(p,1,1,1); C=(V*U.H); Hp=U*H*U.H; vp=U*v
    for z in zlist:
        w=(Hp+z*s.eye(4)).inv()*vp
        assert eq(C*w,s.zeros(1,1))
        for alpha in [Z(1),Z(10),Z(10000)]:
            fixed=(Hp+alpha*C.H*C+z*s.eye(4)).inv()*vp
            assert eq(w,fixed)
        assert not eq((Hp+C.H*C+z*s.eye(4)).inv(),(Hp+z*s.eye(4)).inv())
# Actual twist derivative analogous to e^{ik}; the original first response is
# not generally itself horizontal even when the complete family is horizontal.
U1=s.diag(I,0,0,0); V1=V*U1.H
for z in zlist:
    w=(H+z*s.eye(4)).inv()*v
    v1=U1*v; J1=U1*H+H*U1.H
    w1=(H+z*s.eye(4)).inv()*(v1-J1*w)
    assert eq(V*w1,-V1*w) and not eq(V*w1,s.zeros(1,1))
# Finite interpolation used only at signed actual grid nodes. Exact coefficient
# on degree 2m polynomials and deliberate nonzero unseen degree-2m+1 alias.
for m in range(1,8):
    x=s.symbols('x'); f=sum(Z(1+j*j)*x**j for j in range(2*m+1))
    for delta in [s.Rational(1,7),s.Rational(1,23)]:
        nodes=[j*delta for j in range(-m,m+1)]
        interp=sum(f.subs(x,u)*s.prod((x-v)/(u-v) for v in nodes if v!=u) for u in nodes)
        assert s.diff(interp,x).subs(x,0)==s.diff(f,x).subs(x,0)
        q=s.prod(x-y for y in nodes)
        assert abs(s.diff(q,x).subs(x,0))==s.factorial(m)**2*delta**(2*m)
for e in [F(1,32),F(1,8),F(1,2)]:
    assert F(3,2)*(-6-F(15,48)-2*e)+6+F(15,16)+F(5,2)==-F(1,32)-3*e
assert 1-F(4,3)/2==F(1,3) and 1-F(2,3)/2==F(2,3)
print(f'{len(pins)} source pins; 16 fourier adjoint-star contractions; 45 penalized complex-frequency forced solves, 15 noncommutation/full-inverse guards; 3 nonzero-slope Ward checks; 14 interpolation alias pairs, scale margins OK')
