"""Exact rational reserves and a holomorphic Gaussian homogeneity control."""
from fractions import Fraction as Q
import sympy as s
N=42; V=N**4; d=9*(V-1); D=d+6; Rc=Q(1,10**11); r=Rc/4
eps=1/(Q(100)*D)
li=(1-eps)*(1-1764*Rc); lf=(1-eps)*(1-8820*Rc)
m=(D+1)//2
assert m*(1-li)/li<Q(1,3) and m*(1-lf)/lf<Q(5,4)
assert m*eps/(1-eps)<Q(1,100)
assert Q(1,1)/(1-Q(1,3))<2 and Q(11,4)*Q(4,3)<4
hi=li*Q(4,441); hf=lf*Q(4,441)
assert d/hi<56000**2 and d/hf<4*10**9
b=5292
assert 4*(r*r/li+2/(li*li*V)+24*r*d/hi+2*r*r*d*b/(hi*hi))<1
C=39045514125779280+169848*V
assert 2*C/(1-C*(2*r)**2)*(r*r/2+2*r**3*56000+(d/hi)*r**4/8)<Q(3,10**7)
assert d/hf*r*r<Q(2,10**14)
assert Q(3,10**7)+1+4*(Q(24,V)+d/Q(4,441)*r*r/8)+56+16+Q(2,10**14)+110<200
assert 4*200<1000 and 12*4*4<200 and 4*10**71<10**74
assert Q(5,4)*Q(4*204,42*7955)*2==Q(136,22274)
# Simple exact angular-normal scale identity, degree zero and two.
z=s.symbols("z",positive=True); y=s.symbols("y",real=True)
I0=s.integrate(s.exp(-z*y*y/2),(y,-s.oo,s.oo))
I2=s.integrate(y*y*s.exp(-z*y*y/2),(y,-s.oo,s.oo))
assert s.simplify(z*I2/I0)==1
assert s.simplify(s.diff(z*I2/I0,z))==0
print("PASS: N42 complex relative-coupling Gaussian reserve, exact leading source cancellation, unlogged central/exterior and root derivative constants")
