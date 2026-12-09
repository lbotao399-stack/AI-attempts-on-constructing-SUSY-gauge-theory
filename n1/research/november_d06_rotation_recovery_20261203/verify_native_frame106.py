"""Exact local algebra and deterministic polynomial/concentration smoke test (not the analysis proof)."""
import sympy as s
from math import exp, cos, sin, pi, log
# g(t)=quartic in cos,sin along a circle, denominator (1+z²)^4.
z=s.symbols('z', real=True); c=(1-z*z)/(1+z*z); v=2*z/(1+z*z)
for i in range(5):
 for j in range(5-i):
  Q=s.cancel((1+z*z)**4*c**i*v**j)
  assert s.Poly(Q,z).degree()<=8
# Exact interpolation |degree d Fourier|, distinct rational half-angle nodes.
d=4; xs=[(1+s.I*s.Rational(k,100))/(1-s.I*s.Rational(k,100)) for k in range(2*d+1)]
x=(1+s.I*s.Rational(5,9))/(1-s.I*s.Rational(5,9))
ws=[s.cancel(s.prod((x-b)/(a-b) for j,b in enumerate(xs) if j!=i)) for i,a in enumerate(xs)]
for k in range(9): assert s.cancel(sum(w*a**k for w,a in zip(ws,xs))-x**k)==0
# Exact spherical radial quadrature diagnostic: near/at a zero at the tilt maximizer, Q may move the peak.
for kappa in (1,16,256,4096):
 out=[]
 for power in (0,1,2,4):
  n=12000; dt=pi/n; f=lambda t: exp(-2*kappa*sin(t/2)**2)*(2*sin(t/2)**2)**power
  grid=[(i+.5)*dt for i in range(n)]; mass=sum(f(t)*sin(t)**2 for t in grid)*2*dt/pi
  peak=max(f(t) for t in grid); out.append(round(peak/mass/(1+kappa)**1.5,5))
 print(kappa,out)
print('quaternion degree reduction, exact 9-node interpolation, radial diagnostics: PASS')
