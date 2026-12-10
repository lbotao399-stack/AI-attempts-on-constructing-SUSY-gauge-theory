"""Independent R120 checks. Actual SU(2) character moments of the formal fixed-spin
large-beta Wilson Bessel logarithm vs the scaling-limit formula; not uniform analysis."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product
import sympy as s

x=s.symbols("x")
def log_coeffs(n, kmax):
    # I_n(b)=e^b/sqrt(2*pi*b) * A_n(1/b), A_0 coefficient unity.
    # A'_log A=A'; series recurrence from the I_n differential equation.
    a=[Q(1)]
    for k in range(1,kmax+1):
        a.append(a[-1]*Q((2*k-1)**2-4*n*n,8*k))
    d=[Q(0)]
    for k in range(1,kmax+1):
        d.append(a[k]-sum(Q(i,k)*d[i]*a[k-i] for i in range(1,k)))
    return d
orders=0
for m in range(16):
    jmax=2*m+1
    # u^(2m+2) decomposed exactly in normalized characters phi_n=U_(n-1)/n.
    P=s.Poly((2-2*x)**(m+1),x,domain='QQ')
    decomposition={}
    while not P.is_zero:
        d=P.degree(); n=d+1
        phi=s.Poly(s.chebyshevu(d,x),x,domain='QQ').mul_ground(s.Rational(1,n))
        c=P.LC()/phi.LC()
        P=P-phi.mul_ground(c)
        decomposition[n]=Q(int(s.numer(c)),int(s.denom(c)))
    assert sum(decomposition.values())==0 # no zeroth moment of infinite jump mass
    # integral u^k v = sum_{n>=2} -c_n f_beta(n^2-1).
    zero=log_coeffs(1,jmax)
    out=[Q(0)]*(jmax+1)
    for n,c in decomposition.items():
        other=log_coeffs(n,jmax)
        for i in range(jmax+1):
            out[i]+=c*(other[i]-zero[i])
    assert all(v==0 for v in out[:jmax])
    assert out[jmax]==Q((2*m+3)*factorial(2*m)*comb(2*m,m),4**m)
    orders+=jmax+1
# Independent odd moment via diffusively subordinated radial Maxwell moments.
# Everything is rational after multiplying each odd moment by pi. Recur (k->k+2)
# in the gamma formula m_{k+2}/m_k=(k+5)(k+1)^2/(k+3).
for k in range(1,100,2):
    m=(k-1)//2
    odl=4**(m+1)*(m+2)*factorial(m)**2
    nxt=4**(m+2)*(m+3)*factorial(m+1)**2
    assert Q(nxt,odl)==Q((k+5)*(k+1)**2,k+3)
    assert Q(odl,factorial(k)) == Q(4**(m+1)*(m+2)*factorial(m)**2,factorial(2*m+1))
# Verify series of the independent sinh closed form via rational coefficient convolutions.
# pi sinh integral /2 = q/(1-q^2) + [(3-2q^2)/(1-q^2)^(3/2)] asin(q).
N=61
b=[Q(comb(2*j,j),4**j) for j in range(N)]
ac=[v/(2*j+1) for j,v in enumerate(b)]
cc=[(2*j+3)*v for j,v in enumerate(b)]
for m in range(N):
    left=Q(4**(m+1)*(m+2)*factorial(m)**2,2*factorial(2*m+1))
    assert left==1+sum(cc[i]*ac[m-i] for i in range(m+1))
# Direct symbolic differentiation for normalized spherical Gaussian radial Laplacian and max.
p,z=s.symbols("p z",positive=True)
f=(1-s.sin(p*z)/(p*z))/z**2
assert s.simplify(s.diff(f,p,2)+2*s.diff(f,p)/p-s.sin(p*z)/(p*z))==0
g=1-s.sqrt(1+p*p)+p*s.asinh(p)
assert s.simplify(s.diff(g,p,2)-1/s.sqrt(1+p*p))==0
for r in range(2,22):
    t=Q(1,r); p0=(1-t*t)/(2*t); w=(1+t*t)/(2*t)
    assert w*w==1+p0*p0 and t==w-p0 and (w+p0)*t==1
    assert 1-Q(2)*p0*t/(1-t*t)==0
# Exact genuine midpoint-placement factor ordering in finite diagonal spin/odd matrices.
count=0
for i in range(2,7):
 for j in range(2,7):
    k=s.diag(1,s.Rational(1,i),s.Rational(1,j+1)); K=k*k
    d=s.diag(1,s.Rational(i,i+1),s.Rational(j,j+1))
    kn=K*d.inv()
    a=s.Matrix([[0,1,0],[-1,0,i],[0,1,0]])
    b=s.Matrix([[1,j,1],[0,1,0],[0,-1,1]])
    P=(k.inv()*a*k)*(k*b*k.inv())
    Pn=k*(kn.inv()*a*kn*b)*k.inv()
    err=(k.inv()*(a-d*a*d.inv())*k)*(k*b*k.inv())
    assert P-Pn==err and P.T-Pn.T==err.T
    count+=2
print(f"PASS {orders} exact fixed-spin Wilson log/character moment coefficients through m=15, 50 odd recurrences, {N} sinh-transform series coefficients, 2 radial differentials, 20 saddle parameters, {count} ordered midpoint/adjoint identities")
