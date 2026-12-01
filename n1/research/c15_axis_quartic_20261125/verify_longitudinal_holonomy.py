#!/usr/bin/env python3
"""Exact harmonic-holonomy control for the nonlinear one-axis lift."""
import json
import sympy as S

# Independent first-step rational Hessian solve for terminal profile (1,2,3).
y=S.Matrix([1,2,3]); n=9
A=S.zeros(n,n)
for x in range(n):
    A[x,x]+=54
    A[x,(x-1)%n]-=27
    A[x,(x+1)%n]-=27
    for z in range(3*(x//3),3*(x//3)+3):
        A[x,z]+=1
f=A.inv()*S.Matrix([y[x//3] for x in range(n)])
assert list(f)==[S.Rational(61,96),S.Rational(29,48),S.Rational(29,48),
                 S.Rational(61,96),S.Rational(2,3),S.Rational(67,96),
                 S.Rational(35,48),S.Rational(35,48),S.Rational(67,96)]

# Twice the argument of E exp(i*t*r/2) is obtained from its formal logarithm.
t=S.symbols('t',real=True)
m1,m2,m3=S.symbols('m1 m2 m3',real=True)
z=1+S.I*t*m1/2-t*t*m2/8-S.I*t**3*m3/48
phase=S.expand(2*S.im(S.series(S.log(z),t,0,4).removeO()))
phase3=-m3/24+m1*m2/8-m1**3/12
assert S.expand(phase-t*m1-t**3*phase3)==0

linear=[]; cubic=[]
for X in range(3):
    residual=[s*(f[3*X+r]-f[(3*X+3+r)%n]) for r in range(3) for s in range(3)]
    moments=[sum(v**k for v in residual)/9 for k in range(1,4)]
    linear.append(moments[0])
    cubic.append(S.factor(phase3.subs(dict(zip((m1,m2,m3),moments)))))
assert sum(linear)==0
assert cubic==[S.Rational(55,5308416),S.Rational(55,5308416),-S.Rational(43,10616832)]
assert sum(cubic)==S.Rational(59,3538944)

print(json.dumps({
    'terminal_profile':[str(v) for v in y],
    'incoming_linear_profile':[str(v) for v in f],
    'block_longitudinal_phase_linear':[str(v) for v in linear],
    'block_longitudinal_phase_cubic':[str(v) for v in cubic],
    'sum_phase_linear':str(sum(linear)),
    'sum_phase_cubic':str(sum(cubic)),
    'required_total_fine_longitudinal_angle_cubic':str(-sum(cubic)),
    'scope':'Finite exact Taylor coefficients; not a uniform nonlinear chart.'
},indent=2,sort_keys=True))
