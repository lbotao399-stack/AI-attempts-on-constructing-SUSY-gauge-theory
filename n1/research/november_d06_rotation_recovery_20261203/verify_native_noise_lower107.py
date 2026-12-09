"""Independent exact finite controls and labelled analytic quadrature diagnostics.
Run python3 -I -B. No stochastic simulation or finite data used as a proof."""
from fractions import Fraction as F
from itertools import combinations, product
from math import exp, sqrt, pi, erfc

def finite_bathtub():
    n=10
    w=[F((i//2+1)**3,13) for i in range(n)]
    ct=0
    for k in range(n+1):
        top=sum(w[n-k:],F(0)) if k else F(0)
        for S in combinations(range(n),k):
            assert sum((w[i] for i in S),F(0))<=top
            ct+=1
    return ct

def finite_tilt():
    radii=list(range(7));ct=0
    for k in range(1,7):
        for masses in product((1,2), repeat=7):
            # Increasing q makes these masses more concentrated toward zero.
            for q in (F(1,1),F(3,2),F(11,4)):
                u=[F(x)*q**(-i) for x,i in zip(masses,radii)]
                assert sum(u[k:])*sum(masses) <= sum(masses[k:])*sum(u)
                ct+=1
    return ct

def checked_haar():
    ct=0
    for i in range(1,60):
        t=F(i,60)
        # Rational Pythagorean version of exact r=2 sin(theta/2) Jacobian.
        s=2*t/(1+t*t); c=(1-t*t)/(1+t*t); r=2*s
        assert s*s+c*c==1 and (2*s*c)**2==r*r*(1-r*r/4)
        ct+=1
    return ct

def quad(f,a,b,n=12000):
    h=(b-a)/n
    return h/3*(f(a)+f(b)+sum((4 if i%2 else 2)*f(a+i*h) for i in range(1,n)))

def diagnostic(beta, delta):
    # Integrate rescaled tail on x=sqrt(beta)*r and use an endpoint
    # transform for the fixed-radius prefactor (avoids exp underflow).
    den=quad(lambda x:x*x*sqrt(max(0.,1-x*x/(4*beta)))*exp(-x*x/2),0,min(14.,2*sqrt(beta)))
    tmax=min(42.,beta*(4-delta*delta)/2)
    num_e=quad(lambda y:sqrt(delta*delta+2*y/beta)*sqrt(max(0.,1-(delta*delta+2*y/beta)/4))*exp(-y),0,tmax)
    rel=(num_e/den)/(sqrt(2/pi)*delta*sqrt(1-delta*delta/4))
    L=1.5
    scaled=quad(lambda x:x*x*sqrt(max(0.,1-x*x/(4*beta)))*exp(-x*x/2),L,min(14.,2*sqrt(beta)))/den
    ref=erfc(L/sqrt(2))+sqrt(2/pi)*L*exp(-L*L/2)
    return rel,scaled,ref

if __name__=='__main__':
    print('exact:',finite_bathtub(),'equal-mass selections;',finite_tilt(),'monotone reweightings;',checked_haar(),'Haar factors')
    for beta in (1024,16384,262144):
        print('diagnostic only: beta=%d fixed-ratio=%.9f moving-tail=%.9f chi3=%.9f'%((beta,)+diagnostic(beta,1/8)))
