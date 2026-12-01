"""Exact local Ward contacts and gamma-tilted moments; Bessel diagnostic."""
import sympy as S
from itertools import product
q,w1,w2,w3,x=S.symbols('q w1 w2 w3 x',real=True)
w=[w1,w2,w3]
def D(a,f):
    j=-w[a]*S.diff(f,q)/2
    for b in range(3):
        coef=(q*int(a==b)+sum(S.LeviCivita(a,c,b)*w[c] for c in range(3)))/2
        j+=coef*S.diff(f,w[b])
    return S.expand(j)
# Work with factored derivatives D(k_x f)/k_x to preserve contacts.
def J(a,f): return D(a,f)+x*D(a,q)*f
for a,b in product(range(3),repeat=2):
    assert S.simplify(2*(J(a,J(b,1))+J(b,J(a,1)))/x**2
                      +q*int(a==b)/x-w[a]*w[b])==0
    assert S.simplify(J(a,J(b,1))-J(b,J(a,1))
      +sum(S.LeviCivita(a,b,c)*J(c,1) for c in range(3)))==0
u=S.symbols('u',positive=True)
y=S.symbols('y',positive=True)
for k in range(5):
    ur=S.Rational(1,200)
    lhs=S.integrate(y**(k+S.Rational(1,2))*S.exp(-y*(1+ur/(2*(1-ur)))),
                    (y,0,S.oo))
    rate=1+u/(2*(1-u))
    # Dependence in u can be checked symbolically on u<1, exact rational below.
    assert S.simplify(lhs.subs(u,S.Rational(1,200))
        -S.gamma(k+S.Rational(3,2))*rate.subs(u,S.Rational(1,200))**(-k-S.Rational(3,2)))==0
assert S.simplify(3/(1-u)-3*(1-u)/(2-u)/(1-u)**2-3/(2-u))==0
print("18 exact joined/asymmetric kinetic contacts; five tilted gamma moments and joined limit pass.")
# Independent finite-scale floating diagnostic only; exact all-d derivation in note.
from math import log,sqrt
from scipy.special import ive
n=0
for beta,u0,d in product((5,14,53,200),(.005,.01,.04), (1,2,4,8,16,32,64,128,256)):
    z=(1-u0)*beta
    a,b=ive(d,z),ive(d,beta)
    if a>0 and b>0:
        lhs=log(a/b)-log(1-u0)
        rhs=-2.5*log(1-u0)-u0*beta*(sqrt(1+(d/beta)**2)-1)
        assert lhs<=rhs+1e-9
        n+=1
print(n,"Bessel ratio diagnostic cases pass.")
