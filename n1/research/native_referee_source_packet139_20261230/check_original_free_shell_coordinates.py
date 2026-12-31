#!/usr/bin/env python3
# Original Algebra t^nu=(gamma_nu C_old^-1) upper-right, Curl p_alpha=partial_{alpha+}, d_alpha=partial_{alpha-}.
# Actual U01 gammaSpin and literal C_old; dotted basis chosen 0=-,1=+.
import sympy as S
I=S.I; g=[S.Matrix(v) for v in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
C=S.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]])
t=[a*C.inv() for a in g]
D=S.Matrix([[t[nu][a,2+b] for nu in range(4)] for b in [1,0] for a in range(2)])
coords=D.inv().T
x=S.Matrix(S.symbols('x1:5',real=True)); z0,z1,y0,y1=coords*x
assert (D*coords.T)==S.eye(4)
assert S.expand(y0-S.conjugate(z1))==0 and S.expand(y1+S.conjugate(z0))==0
assert S.expand(z0*y1-z1*y0+(x.dot(x))/4)==0
A=S.Matrix([[0,0,0,-1],[0,0,-1,0],[0,-1,0,0],[-1,0,0,0]])
assert A.T*A==S.eye(4) and A.det()==1
u=A*x; zz0,zz1=u[0]+I*u[1],u[2]+I*u[3]
yy0,yy1=-S.conjugate(zz1),S.conjugate(zz0)
assert S.expand(zz0-2*z0)==0 and S.expand(zz1-2*z1)==0
assert S.expand(yy0+2*y0)==0 and S.expand(yy1+2*y1)==0
assert S.expand(zz0*yy1-zz1*yy0-x.dot(x))==0
# New coords have p_old=2 p_formal and d_old=-2 d_formal.
Dformal=S.diag(S.Rational(1,2),S.Rational(1,2),-S.Rational(1,2),-S.Rational(1,2))*D
assert Dformal*S.diag(2,2,-2,-2)*coords.T != S.eye(4) # scaling acts on rows, not real-axis slots
Xformal=S.diag(2,2,-2,-2)*coords
assert (Dformal*Xformal.T).applyfunc(S.simplify)==S.eye(4)
U=S.diag(I,-I)
assert U.det()==1 and U.H*U==S.eye(2) and 2*I*U==S.diag(-2,2)
print('PASS Curl dual coordinates and metric, proper real signed permutation, dotted derivative normalization.')
print('Old coordinate rows:',coords)
print('Formal derivative rows p0,p1,d0,d1 in old axes:',Dformal)
print('diag(-2,2)=2i diag(i,-i), unitary determinant-one basis rotation plus common scalar.')
