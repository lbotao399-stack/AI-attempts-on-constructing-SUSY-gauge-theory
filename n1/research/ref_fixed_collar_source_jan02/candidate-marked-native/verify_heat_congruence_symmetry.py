import sympy as s
from itertools import product
I=s.I
g=[s.Matrix(z) for z in [
[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]],
[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
[[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]],
[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]]]
G=s.diag(1,1,-1,-1);J=s.diag(s.Matrix([[0,1],[-1,0]]),s.Matrix([[0,1],[-1,0]])); C=G*J
for i in range(4):
 U=g[i]*G
 assert U.H*U==s.eye(4)
 assert U*J*U.T==J
 assert U*G*U.H==-G
 assert (I*U)*C*(I*U).T==C
 for j in range(4):
  assert U*g[j]*U.H==((-1 if i==j else 1)*g[j])
U=g[3]*G; R=J*U
assert U==U.conjugate() and J*U==U*J
assert R==-C*g[3] and R.T==R
assert -R*(-C)*R.T==-C
print('actual four signed reflection pins, Majorana phase, and time Wick covariance PASS')
