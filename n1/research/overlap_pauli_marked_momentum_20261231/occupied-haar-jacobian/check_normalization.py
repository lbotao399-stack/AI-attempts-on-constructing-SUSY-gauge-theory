#!/usr/bin/env python3
"""Independent algebra/normalization diagnostics, not substitute for Lean."""
import sympy as s
I=s.I
a,b,c,d,r,t=s.symbols('a b c d r t',real=True)
x,y,z=s.symbols('x y z',real=True)
p=s.Matrix([x,y,z])
sigma=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
H=x*sigma[0]+y*sigma[1]+z*sigma[2]
Q=lambda a,b,c,d:s.Matrix([[a+I*d,c+I*b],[-c+I*b,a-I*d]])
eye=s.eye(2)
assert (Q(a,b,c,d)*Q(a,b,c,d).conjugate().T-(a*a+b*b+c*c+d*d)*eye).applyfunc(s.expand)==s.zeros(2)
assert s.expand(Q(a,b,c,d).det())==a*a+b*b+c*c+d*d
assert (H*H-(x*x+y*y+z*z)*eye).applyfunc(s.expand)==s.zeros(2)
assert (s.cos(r)*eye+I*t*H-Q(s.cos(r),t*x,t*y,t*z)).applyfunc(s.expand)==s.zeros(2)
# Exact signs of the three noncommuting Pauli products.
for j,k,l in [(0,1,2),(1,2,0),(2,0,1)]:
    assert sigma[j]*sigma[k]==I*sigma[l]
    assert sigma[k]*sigma[j]==-I*sigma[l]
# Reject flipped y component of the quaternion/Pauli identification.
assert (s.cos(r)*eye+I*t*H-Q(s.cos(r),t*x,-t*y,t*z))!=s.zeros(2)
# Algebraic cone determinant after imposing scalar root²=1−b².
u=s.symbols('u',nonzero=True,real=True)
M=s.BlockMatrix([[s.Matrix([[u]]),-r*p.T/u],[p,r*s.eye(3)]]).as_explicit()
det=s.factor(M.det())
assert s.simplify(det-r**3*(u*u+x*x+y*y+z*z)/u)==0
s0,q0=s.symbols('s0 q0',real=True)
D=s0*s.eye(3)+q0*p*p.T
assert s.expand(D.det()-(s0**3+s0**2*q0*(x*x+y*y+z*z)))==0
ss=s.sin(r)/r
qq=(s.cos(r)*r-s.sin(r))/r**3
assert s.simplify(ss**3+ss**2*qq*r*r-s.cos(r)*ss**2)==0
# Half sphere probability exactly 1/2; no renormalization.
v=s.symbols('v',positive=True,real=True)
assert s.integrate(4*s.pi*v*v/(2*s.pi**2*s.sqrt(1-v*v)),(v,0,1))==s.Rational(1,2)
assert s.integrate(4*s.pi*r*r*(s.sin(r)/r)**2/(2*s.pi**2),(r,0,s.pi/2))==s.Rational(1,2)
assert s.limit((s.sin(r)/r)**2/(2*s.pi**2),r,0)==1/(2*s.pi**2)
print('PASS exact quaternion determinant/unitarity, Pauli square, all 6 noncommuting Pauli signs, flipped-y mutation rejected, cone and radial determinant algebra, normalized positive hemisphere mass 1/2 twice, continuous origin.')
