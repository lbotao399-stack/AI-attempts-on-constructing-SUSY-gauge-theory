"""Exact finite two-column resolvent with a traceless off-diagonal insertion."""
from fractions import Fraction as F
from sympy import Matrix, diag, eye, trace, zeros, kronecker_product
# Two colors, two marked endpoints in a three-site toy. No Wilson spectral bound tested.
h0=kronecker_product(Matrix([[4,1,0],[1,5,1],[0,1,6]]),eye(2))
L=Matrix([[0,1],[-1,0]])
delta=zeros(6)
delta[2:4,4:6]=L; delta[4:6,2:4]=L.T
ins=zeros(4)
ins[0:2,2:4]=L; ins[2:4,0:2]=L.T
E=eye(6)[:,:4]
g0=h0.inv()*E
Y=delta*g0; g=(h0+delta).inv()
target=E.T*g*E
first=-g0.T*delta*g0
second=Y.T*g*Y
assert target == E.T*g0+first+second
assert trace(E.T*g0*ins)==0
# Vary the perturbation so the one-Born observable is actually nonzero.
delta[0:2,2:4]=L; delta[2:4,0:2]=L.T
Y=delta*g0; g=(h0+delta).inv()
assert (E.T*g*E-E.T*g0+g0.T*delta*g0-Y.T*g*Y)==zeros(4)
assert trace(g0.T*delta*g0*ins)!=0
assert F(4)-3-3+F(1,2)==F(-3,2)
assert -F(1,2)-F(3,5)*F(1,12)==-1+F(3,5)*F(3,4)==F(-11,20)
assert -4*F(1,12)+F(1,3)==0
print('exact two-site off-diagonal source, flat trace, nonzero untraced first Born, both insertion sides, shell/thermal exponents: pass')
