#!/usr/bin/env python3
# Old physical free field-order XX^T kernel, exact all real x; arbitrary
# derivative reflection follows differentiating this identity.
import sympy as s
I=s.I
x=s.symbols('x0:4',real=True)
M=s.Matrix([[x[3]-I*x[2],-I*x[0]-x[1]],[-I*x[0]+x[1],x[3]+I*x[2]]])
eps=s.Matrix([[0,1],[-1,0]]); C=s.diag(-eps,eps)
S=s.BlockMatrix([[s.zeros(2),-eps],[eps,s.zeros(2)]]).as_explicit()
D=s.BlockMatrix([[s.zeros(2),M],[M.adjugate(),s.zeros(2)]]).as_explicit()
K=-D*C.inv() # common real scalar |x|^-4/π² omitted
flip={x[0]:-x[0],x[1]:-x[1],x[2]:-x[2],x[3]:x[3]} # -r x
Kp=K.subs(flip,simultaneous=True)
assert ((S*Kp*S.T).T-K.conjugate()).applyfunc(s.expand)==s.zeros(4)
assert (K+K.subs({z:-z for z in x},simultaneous=True).T).applyfunc(s.expand)==s.zeros(4)
assert S.conjugate()*S==s.eye(4)
print('PASS exact old free Majorana ordered-pair reflection, graded exchange and anti-linear star squared for arbitrary real separation.')
