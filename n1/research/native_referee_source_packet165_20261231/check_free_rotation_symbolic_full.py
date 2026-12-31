#!/usr/bin/env python3
# All matrices symbolic, with adjugate instead of inverse; no numeric samples.
import sympy as s
I=s.I
# Use real formal symbols: in the star identity conjugated variables are
# arbitrary independent replacements; conjugation acts on I in coefficients.
a=s.symbols('a:4',real=True); b=s.symbols('b:4',real=True); c=s.symbols('c:4',real=True);d=s.symbols('d:4',real=True)
A=s.Matrix(2,2,a); B=s.Matrix(2,2,b); C=s.Matrix(2,2,c);D=s.Matrix(2,2,d)
t=[s.Matrix([[0,-I],[-I,0]]),s.Matrix([[0,-1],[1,0]]),s.diag(-I,I),s.eye(2)]
eps=s.Matrix([[0,1],[-1,0]]); S0=s.BlockMatrix([[s.zeros(2),-eps],[eps,s.zeros(2)]]).as_explicit()
J=s.diag(1,1,1,-1)

def zero(M):return M.applyfunc(s.expand)==s.zeros(*M.shape)
def R(A,B):return s.Matrix(4,4,lambda i,j:s.trace(t[i].conjugate().T*A*t[j]*B.T)/2)
def spinrow(A,B):return s.diag(A.adjugate(),B.T)
def spin(A,B):return s.diag(A,B.T.adjugate())
M=s.Matrix(2,2,s.symbols('m:4'))
assert zero(sum((s.trace(t[i].conjugate().T*M)/2*t[i] for i in range(4)),s.zeros(2))-M)
assert R(s.eye(2),s.eye(2))==s.eye(4)
assert zero(R(A,B)*R(C,D)-R(A*C,B*D))
assert zero(spinrow(C,D)*spinrow(A,B)-spinrow(A*C,B*D))
assert zero(R(A.adjugate(),B.adjugate()).conjugate()*J-J*R(B.adjugate(),A.adjugate()))
assert zero(spinrow(A,B).conjugate()*S0-S0*spinrow(B,A))
assert R(-s.eye(2),-s.eye(2))==s.eye(4) and spinrow(-s.eye(2),-s.eye(2))==-s.eye(4)
# Clifford covariance on arbitrary complex point matrix. The spinor inverse
# row is adjugate-form inverse only after det(A)=det(B)=1; polynomial identity
# itself does not need determinant constraints.
def gamma(M):return s.BlockMatrix([[s.zeros(2),M],[M.adjugate(),s.zeros(2)]]).as_explicit()
assert zero(gamma(A*M*B.T)-spin(A,B)*gamma(M)*spinrow(A,B))
C_old=s.diag(-eps,eps)
assert zero(spin(A,B).T*C_old*spin(A,B)-s.diag(-A.det()*eps,B.det()*eps))
print('PASS symbolic arbitrary matrix quaternion basis, point rotation composition, inverse spin rows, old reflected vector/spin star relation, central parity, Clifford covariance and old C congruence with exact det factors.')
