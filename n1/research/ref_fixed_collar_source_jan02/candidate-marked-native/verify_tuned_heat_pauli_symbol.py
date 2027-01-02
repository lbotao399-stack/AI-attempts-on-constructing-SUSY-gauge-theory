"""Exact second-order noncommuting symbol using literal gamma and adjoint real matrices."""
import sympy as s
I=s.I
gamma=[s.Matrix(z) for z in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]
]]
J=[s.Matrix(z) for z in [
[[0,0,0],[0,0,-1],[0,1,0]],
[[0,0,1],[0,0,0],[-1,0,0]],
[[0,-1,0],[1,0,0],[0,0,0]]
]]
Z=s.zeros(12); E=s.eye(12)
for k in range(1,7):
 # genuinely noncommuting antihermitian covariant derivatives on one fixed AP-style Fourier mode;
 # symbolic p values are arbitrary rational to check exact algebra.
 d=[s.Rational(k+i,3)*J[i%3]+s.Rational(2+i,k+1)*J[(i+1)%3]+I*s.Rational(i+1,5)*s.eye(3) for i in range(4)]
 Dc=sum((s.kronecker_product(gamma[i],d[i]) for i in range(4)),Z)
 Delta=sum((s.kronecker_product(s.eye(4),x*x) for x in d),Z)
 F=sum((s.kronecker_product(gamma[i]*gamma[j],d[i]*d[j]-d[j]*d[i]) for i in range(4) for j in range(i+1,4)),Z)
 assert (Dc*Dc-Delta-F).applyfunc(s.expand)==Z
 assert F!=Z
 # W=-1+aD_c-a² Delta/2. W†W a² coefficient=Delta-D_c².
 H2_second=Delta-Dc*Dc
 assert (H2_second+F).applyfunc(s.expand)==Z
 # Dsign second coefficient from W(H²)^(-1/2) with W0=-1.
 D_second=(-Delta/2+H2_second/2)/2
 assert (D_second+Dc*Dc/4).applyfunc(s.expand)==Z
 # R the coefficient g_T(1) U0 X2 /2, U0=-1, g_T(1)=T sech²T/2.
 gt=s.symbols('gt')
 R_second=-gt*H2_second/2
 assert (R_second-gt*F/2).applyfunc(s.expand)==Z
print('six exact noncommuting spin-color second-order symbols PASS')
