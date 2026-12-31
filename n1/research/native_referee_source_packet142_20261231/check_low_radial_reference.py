#!/usr/bin/env python3
# Literal low classical formal Label radial chart weights 3, 7/2, 4;
# check EOM jet map and kernel dimensions exactly, native U01 gammaSpin.
import sympy as s
I=s.I; g=[s.Matrix(v) for v in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
# derivative slot y=(mu,beta), EOM sum gamma_mu y_mu
D=s.Matrix.hstack(*g)
assert D.rank()==4 and D*g[0].col_join(s.zeros(12,4))==s.eye(4)
K=s.Matrix.hstack(*D.nullspace())
assert K.shape==(16,12) and D*K==s.zeros(4,12) and K.rank()==12
# X_alpha times derivative slot. Restrict coefficient linear maps to EOM solution.
R=s.kronecker_product(s.eye(4),K.T)
E=s.kronecker_product(s.eye(4),D.T)
assert R.shape==(48,64) and R.rank()==48 and E.shape==(64,16) and E.rank()==16
assert R*E==s.zeros(48,16)
# Other independent low label coordinates unaffected by free field equations.
# XX: Antisymmetric spin pairs. FX: two-form × spinor. FF: symmetric two-form pairs.
xx=4*3//2; fx=6*4; ff=6*7//2
assert (xx,fx,ff+64,ff+R.rank())==(6,24,85,69)
print('PASS exact low radial free-null chart: XX=6, FX=24, FF=21, X DX=64; Dirac solution jet rank12, EOM kernel16; free V4=69.')
print('A(0)=0 radial, so D X(0)=∂X(0), F(0)=dA(0); no commutator correction at these weights.')
