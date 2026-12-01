#!/usr/bin/env python3
"""Independent exact algebra review of PR71; no full-space minimizer claim."""
import json
import sympy as S

t = S.symbols('t')
m1,m2,m3,m4 = S.symbols('m1 m2 m3 m4')
p,w = S.symbols('p w')
n = S.symbols('n', integer=True, positive=True)
r = S.symbols('r', integer=True)
q = 1-m2*t**2/8+m4*t**4/384
s = m1*t/2-m3*t**3/48
transition = S.series(4*(S.sqrt(q*q+s*s)-q), t, 0, 5).removeO().expand()
expected4 = -m1*m3/24+m1*m1*m2/16-m1**4/32
assert S.expand(transition.coeff(t,2)-m1*m1/2)==0
assert S.expand(transition.coeff(t,4)-expected4)==0

angles=[(23*w-32*p)/27,26*(w-p)/27,(32*w-23*p)/27]
moments={m1:sum(angles)/3,m2:sum(v*v for v in angles)/3,m3:sum(v**3 for v in angles)/3}
T=S.expand(expected4.subs(moments,simultaneous=True))
claimedT=-(w-p)**2*(22031*p*p-34990*p*w+22031*w*w)/1889568
assert S.expand(T-claimedT)==0

# Sum independently over all n fine positions, keeping the endpoint term.
left=p+r*(w-p)/n
right=p+(r+1)*(w-p)/n
fine=S.summation(right**4,(r,0,n-1))/n
fine_symmetric=(p**4+p**3*w+p*p*w*w+p*w**3+w**4)/5+(w-p)*(w**3-p**3)/(3*n*n)-(w-p)**4/(30*n**4)
assert S.simplify(fine-fine_symmetric-(w**4-p**4)/(2*n))==0

# Fourth degree n^-8; transverse multiplicity n^3, and n terms.
transition_sum=S.summation(T.subs({p:left/n**2,w:right/n**2},simultaneous=True)*n**3,(r,0,n-1))
claimed_sum=-(w-p)**2*(3024*(p*p+p*w+w*w)/n**6+19007*(w-p)**2/n**8)/1889568
assert S.simplify(transition_sum-claimed_sum)==0

first_bare=-fine_symmetric.subs(n,3)/(96*81)
first=S.expand(first_bare+T)
claimed_first=(-44177*(p**4+w**4)+158024*(p**3*w+p*w**3)-228180*p*p*w*w)/3779136
assert S.expand(first-claimed_first)==0
assert S.simplify(first.subs(p,w)+w**4/7776)==0

transition_l1=sum(abs(v) for v in S.Poly(T,p,w).coeffs())
first_l1=sum(abs(v) for v in S.Poly(first,p,w).coeffs())
assert transition_l1<S.Rational(1,5)
uniform_l1=S.Rational(1,96)+S.Rational(81,400)
assert uniform_l1<S.Rational(1,4)
correction_l1=2*(S.Rational(1,4)+S.Rational(1,24)+S.Rational(1,32))+S.Rational(1,96)
assert correction_l1==S.Rational(21,32)<1
first_correction_l1=2*(first_l1+S.Rational(1,24)+S.Rational(1,32))+S.Rational(5,486)
assert first_correction_l1==S.Rational(28987,59049)

# The normalized two-profile obstruction has a nonzero exact quartic gap.
gap=-S.Rational(4459838,200533921)+S.Rational(337693,16777216)
quadratic_gap=(S.Rational(27,119)-S.Rational(9,32))/2
assert gap!=0 and quadratic_gap!=0

print(json.dumps({
    'reviewed_head':'55abb55d3b08115154a567aa79415c8a65211490',
    'symbolic_identities':[
        'Haar quadratic and fourth coefficient',
        'three-path transition polynomial',
        'arbitrary positive integer interpolation sum',
        'arbitrary positive integer transition sum',
        'first-depth polynomial and equal-argument value'],
    'transition_absolute_coefficient_sum':str(transition_l1),
    'first_depth_absolute_coefficient_sum':str(first_l1),
    'uniform_polynomial_bound':str(uniform_l1),
    'uniform_correction_coefficient_bound':str(correction_l1),
    'first_depth_correction_coefficient_sum':str(first_correction_l1),
    'two_profile_quadratic_difference':str(quadratic_gap),
    'two_profile_quartic_difference':str(gap),
    'scope':'Exact algebra only; full-space stationarity and analytic estimates require separate proof.'
},indent=2,sort_keys=True))
