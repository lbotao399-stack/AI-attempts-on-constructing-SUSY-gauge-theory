#!/usr/bin/env python3
"""Independent symbolic review of the saddle ratio and electrostatic-cut contact.
Finite exact checks only, not proof of the uniform Taylor remainder."""
import sympy as S
from math import factorial
from fractions import Fraction as Q

x, eps, z, a, u = S.symbols("x eps z a u", real=True)
def gauss(poly, stiffness):
    """Normalized Gaussian moments by Wick recurrence, stiffness > 0."""
    ans=0
    for (d,), c in S.Poly(S.expand(poly),x).terms():
        if d%2==0:
            ans += c*S.factorial2(d-1)/stiffness**(d//2)
    return S.cancel(ans)

def multiply(A,B,n):
    return [S.expand(sum(A[j]*B[i-j] for j in range(i+1))) for i in range(n+1)]

def ratio(A,B,n):
    output=[]
    for k in range(n+1):
        output.append(S.cancel((A[k]-sum(B[j]*output[k-j] for j in range(1,k+1)))/B[0]))
    return output

# Expand the exact contour exponent after factoring exp(-a x^2/2),
# using the *differential* recurrence for exponentiation rather than series
# division of Bessel. This produces D_j/N_j to eps^8 independently.
order=8
E=[0]*(order+1)
for k in range(1,order+1):
    if k%2:
        E[k]=S.I*u*(-1)**((k-1)//2)*x**(k+2)/factorial(k+2)
    else:
        E[k]=a*(-1)**(k//2+1)*x**(k+2)/factorial(k+2)
H=[S.Integer(1)]
for k in range(1,order+1):
    H.append(S.expand(sum(j*E[j]*H[k-j] for j in range(1,k+1))/k))
amp=[a]
for k in range(1,order+1):
    if k%2:
        amp.append(-S.I*u*(-1)**((k-1)//2)*x**k/factorial(k))
    else:
        amp.append(a*(-1)**(k//2)*x**k/factorial(k))
D=[gauss(h,a) for h in H]
N=[gauss(h,a) for h in multiply(amp,H,order)]
assert all(D[k]==N[k]==0 for k in range(1,order+1,2))
B=ratio(N,D,order)
B[2]=S.cancel(B[2]-1) # raw lambda=I_n/beta
assert B[0]==a
assert S.cancel(B[2]-(-S.Rational(3,2)+u**2/(2*a**2)))==0
parity=0
for k in range(order+1):
    assert S.cancel(B[k].subs(u,-u)-B[k])==0
    assert not B[k].has(S.I)
    parity+=1

# Check small-u re-expansion at exact fixed-index n against the independent
# coefficient recurrence of the modified-Bessel ODE through beta^-4.
# At fixed n, u=n/beta and a=(1+n²/beta²)^1/2.
series_checks=0
for n in range(1,13):
    pred=S.series(sum(z**k*S.cancel(B[2*k].subs({u:n*z,a:S.sqrt(1+n*n*z*z)}))
                      for k in range(order//2+1)),z,0,order//2+1).removeO().expand()
    coeff=[S.Integer(1)]
    for k in range(1,order//2+1):
        coeff.append(-S.Rational(4*n*n-(2*k-1)**2,8*k)*coeff[-1])
    pol=sum(c*z**k for k,c in enumerate(coeff))
    ode=S.series(1-S.Rational(3,2)*z-z*z*S.diff(pol,z)/pol,z,0,order//2+1).removeO().expand()
    assert pred==ode,(n,pred,ode)
    series_checks+=order//2+1

# Laurent circle Fourier coefficient of cos^l, independently of Haar character:
# gamma_j = [coefficient exp(beta cos(theta))]_{n-1} -
#           [same]_{n+1}, giving 2*n I_n(beta)/beta before dim division.
# This verifies actual lambda, first mark and second mark using exact
# convolution by cos(theta) at the marked link.
from math import comb
def circle(l,m):
    if (l-m)%2 or abs(m)>l: return Q(0)
    return Q(comb(l,(l-m)//2),2**l)
def eig(l,n):
    return (circle(l,n-1)-circle(l,n+1))/n
fourier_checks=0
for n in range(1,12):
    for ell in range(25):
        k=ell-(n-1)
        if k>=0 and k%2==0:
            r=k//2
            raw=Q(2*factorial(ell),2**(n+2*r)*factorial(r)*factorial(n+r))
        else:
            raw=Q(0)
        assert eig(ell,n)==raw
        # multiplications by cos and cos^2 are the shifted convolution
        first=((circle(ell,n-2)+circle(ell,n))/2-
               (circle(ell,n)+circle(ell,n+2))/2)/n
        assert first==eig(ell+1,n)
        second=((circle(ell,n-3)+2*circle(ell,n-1)+circle(ell,n+1))/4-
               (circle(ell,n-1)+2*circle(ell,n+1)+circle(ell,n+3))/4)/n
        assert second==eig(ell+2,n)
        fourier_checks+=3

print(f"PASS {parity} real/even saddle coefficients to eps^8, {series_checks} independent fixed-index Bessel ODE coefficient checks, {fourier_checks} Laurent Fourier marked-kernel checks")
# E14 Haar + gauge clover literal-trace coefficients: direct periodic stencil
# with exact scalar forward traces, no assumptions on F (it can encode any
# original gauge history). Retain clock average A_tau.
haar_checks=0
assert -S.Rational(3,16)*(3*4)==-S.Rational(9,4)
for nclock in (4,8,12):
    for seed in range(1,6):
        F=[S.Rational((i+1)*(i+seed)%17-8,20) for i in range(nclock)]
        raw_clover=[S.Rational(3,16)*(F[i-1]+F[i]) for i in range(nclock)]
        gauge=[(raw_clover[i]+raw_clover[(i+1)%nclock])/4 for i in range(nclock)]
        haar=[-S.Rational(3,8)*v for v in F]
        total=[g+h for g,h in zip(gauge,haar)]
        for root in (S.Integer(1),S.I,-S.Integer(1),-S.I):
            def dft(vals): return S.expand(sum(root**(-i)*v for i,v in enumerate(vals)))
            cosine=(root+1/root)/2
            assert S.expand(dft(total)-S.Rational(3,32)*(cosine-3)*dft(F))==0
            haar_checks+=1
print(f"PASS {haar_checks} exact original Haar/common-cell repeated trace clock stencil checks")
