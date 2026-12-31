"""Exact symbolic finite checks, not a full physical Bloch or probability proof."""
import sympy as s
from fractions import Fraction as Q
from itertools import product
from random import Random

rng=Random(143)
x=s.symbols('x0:3'); d=s.symbols('d0:3'); a=s.symbols('a0:3')
w,z=s.symbols('w z')
checks=0
for j in range(24):
    # Arbitrary polynomial on independent oriented-entry coordinates, exact rational.
    f=sum(s.Rational(rng.randint(-5,5),rng.randint(1,7))*
          s.prod(x[i]**n for i,n in enumerate(p))
          for p in product(range(4),repeat=3) if sum(p)<=4)
    # All derivatives at a rational vector with a rational arbitrary direction.
    center=[s.Rational(rng.randint(-3,3),rng.randint(1,5)) for _ in x]
    defect=[s.Rational(rng.randint(-3,3),rng.randint(1,5)) for _ in x]
    tangent=[s.Rational(rng.randint(-3,3),rng.randint(1,5)) for _ in x]
    # F(center+z tangent + w(defect−z tangent)), fixed Y.
    g=s.Poly(s.expand(f.subs(dict(zip(x,[center[i]+z*tangent[i]+w*(defect[i]-z*tangent[i]) for i in range(3)])),simultaneous=True)),w,z)
    lhs=sum(g.coeff_monomial(w**k*z) for k in range(3))
    h=s.Poly(s.expand(f.subs(dict(zip(x,[center[i]+z*tangent[i]+w*defect[i] for i in range(3)])),simultaneous=True)),w,z)
    assert s.simplify(lhs-h.coeff_monomial(w**2*z))==0
    assert sum(g.coeff_monomial(w**k*z) for k in range(5))==0
    checks+=1

# A shared source/coarse derivative index must be assigned to H or score, not both.
# Check exact quotient derivative with both direct and posterior response.
theta=s.symbols('theta')
for a0,b0 in product(range(1,5),repeat=2):
    weights=[s.Rational(a0,a0+b0),s.Rational(b0,a0+b0)]
    H0=[2,-3]; H1=[-4,7]; S=[1,-2]
    Z=sum(weights[i]*(1+theta*S[i]) for i in range(2))
    N=sum(weights[i]*(H0[i]+theta*H1[i])*(1+theta*S[i]) for i in range(2))
    lhs=s.diff(N/Z,theta).subs(theta,0)
    rhs=sum(weights[i]*(H1[i]+H0[i]*S[i]) for i in range(2))-sum(weights[i]*H0[i] for i in range(2))*sum(weights[i]*S[i] for i in range(2))
    assert lhs==rhs

# Exact rational 4-edge curl inequality and strict witness independent of gradients.
curlcases=0
for grad in product(range(-3,4),repeat=3):
    # gradient closes by choosing last edge; prescribed defect only on first.
    g=list(grad)+[-sum(grad)]
    for A in range(1,5):
        r=g[:];r[0]-=A
        assert sum(r)==-A
        assert Q(sum(v*v for v in r),2)>=Q(A*A,8)>0
        curlcases+=1
# Orthogonal adjoint deficit identity for exact rational rotations (trace).
for n in range(1,30):
    a=s.Rational(n*n-1,n*n+1); b=s.Rational(2*n,n*n+1)
    R=s.Matrix([[a,-b,0],[b,a,0],[0,0,1]])
    assert R.T*R==s.eye(3)
    assert s.trace(R-s.eye(3))==-s.trace((R-s.eye(3)).T*(R-s.eye(3)))/2

print(f"PASS: {checks} multivariate exact moving-center polynomial cases, 16 direct+posterior quotient checks, {curlcases} strict circulation controls, 29 exact rotation deficits")
