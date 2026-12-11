"""Finite exact fixtures for the marked-source curl and site read, not a Wilson spectrum."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
import sympy as s

here=Path(__file__).resolve().parent
sub='n1/research/november_d06_rotation_recovery_20261203'
dirs=[here,here.parent/'r146_input',here.parent/'r145_packet',here.parent/'r145_lanes/input'/sub,here.parent/'r141_research',here.parent/'r144_leads/replay_repo'/sub]
pins={'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
'hodge_split141.md':'e2508aa9cb796b5814513d84c1e1ade6c1736f31',
'hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80',
'hodge_retardation142.md':'daf888b3ba1020593972701fba2d806780c8cb51',
'gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
'low_horizontal144.md':'3390c390214f11404eaee6e39cdd95004bf2d95b',
'cartan_horizontal145.md':'7e16a535d0773e3d22df6c7a49f3956f0e7a979f',
'gauge_neutral_jets145.md':'6dd861d5d6ed5cc500a8f1f56d991f064df88a90'}
for name,target in pins.items():
    f=next(d/name for d in dirs if (d/name).is_file())
    b=f.read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==target,name
print(len(pins),'authentic Git blobs verified')

# Integer exponents represent genuine Fourier phases in Z/NZ. Test fixed asymmetric
# tie convention, zero-displacement diagonal, false-wrap guard and binomial factorials.
near=bad=tests=0
for N in (10,16,24):
    center=lambda j:(j+N//2)%N-N//2
    for x,y,z,q in product(range(N),range(N),range(N),(1,2,-1)):
        a=q*center(z-x); b=q*center(z-y); l=q*center(x-y)
        assert (q*x+a-q*z)%N==0 and (q*y+b-q*z)%N==0 and (a+l-b)%N==0
        assert ((abs(center(x-z))==0) == (x==z))
        if x==y: assert a==b
        if 9*max(abs(center(z-x)),abs(center(z-y)))<N:
            assert a+l==b
            near+=1
            for n in (1,2,3,4,7):
                assert Q(b**n-a**n,factorial(n))==sum(Q(l**j*a**(n-j),factorial(j)*factorial(n-j)) for j in range(1,n+1))
        if a+l!=b: bad+=1
        tests+=1
assert near and bad
print(tests,'period/phase triples;',near,'core lift triples,',bad,'nonunwrapped seam witnesses')

# Exact common-sample stencil for H¹ valued polynomials: matching values implies
# matching derivatives for the Taylor polynomials; a real analytic alias CAN have
# a nonzero first derivative unless its remainder bounds are invoked in the proof.
x=s.symbols('x')
for b in (2,3,4,6):
    nodes=list(range(-b,b+1)); basis=[]
    for i in nodes:
        poly=s.Poly(s.prod((x-j)*s.Rational(1,i-j) for j in nodes if i!=j),x)
        basis.append(poly)
    for n in range(5):
        for k in range(2*b+1):
            assert sum(L.nth(n)*i**k for L,i in zip(basis,nodes))==int(k==n)
    alias=s.prod(x-i for i in nodes); assert alias.diff(x).subs(x,0)!=0
print('4 Vandermonde interpolation orders + alias counterguards')

# Exact resolvent identity B H - S B = C d in a toy combined wave with C d w2=0
# and C d Gv2 !=0; L,S do not commute. This deliberately tests ordering, signs
# and reflected left frequency, not the nonlinear manifold differential calculus.
B=s.diag(2,1); Dsig=s.diag(s.Rational(1,4),0); Qsig=B.T*Dsig*B; I=s.eye(2)
w2=s.Matrix([1,0]); v2=s.Matrix([2+s.I,3]); cases=0
for p,k,r in product((4,7),(1,2),(6,9)):
    H=s.Matrix([[p,k],[k,r]]); S=s.Matrix([[p,s.Rational(k,2)],[s.Rational(k,2),r+1]])
    C=B*H-S*B
    assert C*w2==s.zeros(2,1) and S*Dsig!=Dsig*S and S.is_positive_definite and H.is_positive_definite
    for zz in (s.Rational(1,7)+s.I, -s.Rational(1,3)+2*s.I,s.Rational(3,2)):
        G=(H+zz*I).inv(); Y=v2-(H+zz*I)*w2; Ybar=v2-(H+s.conjugate(zz)*I)*w2
        rd=Ybar.conjugate().T; dyn=G*Y
        assert (G*v2-dyn-w2).applyfunc(s.cancel)==s.zeros(2,1)
        err=(S.inv()*(C*G*v2+zz*B*dyn)).applyfunc(s.cancel)
        assert (B*dyn-S.inv()*B*Y+err).applyfunc(s.cancel)==s.zeros(2,1)
        assert (C*G*v2).applyfunc(s.cancel)!=s.zeros(2,1)
        diff=(rd*Qsig*dyn-rd*B.T*Dsig*S.inv()*B*Y)[0]
        assert s.cancel(diff+(rd*B.T*Dsig*err)[0])==0
        assert s.cancel(diff)!=0 # freezing pays a price, not equality
        assert s.cancel((rd*B.T*(Dsig*S.inv()-S.inv()*Dsig)*B*Y)[0])!=0
        if zz!=s.conjugate(zz):
            assert s.cancel(((rd-Y.conjugate().T)*Qsig*dyn)[0])!=0
        cases+=1
print(cases,'exact noncommuting full/static complex-frequency cases with deliberate rejection tests')

# α=A pin gap and dangerous quartic exponents, including nonzero margin and
# actual fixed/joint a powers; logs are treated separately in text.
assert Q(1,3)+Q(2,3)*4==3 and Q(2,3)*4==Q(8,3)
for jstar,gamma,inv in ((2,0,1),(4,3,2)):
    for eta in (Q(1,1000),Q(1,32),Q(1,8)):
        p=inv-gamma+jstar+2+4+Q(15,32)-9-Q(15,32)-3*eta
        assert p==-3*eta<0
        assert inv-gamma+jstar+2+4+Q(15,32)-9-Q(15,32)==0
    for alpha in (Q(1),Q(1,2)):
        assert alpha*(2-Q(4,3))>0
print('bare and penalized γ, σ, clocks and no-slack guards passed')
