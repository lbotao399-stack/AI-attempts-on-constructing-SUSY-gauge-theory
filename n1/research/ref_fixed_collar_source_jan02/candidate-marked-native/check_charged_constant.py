import sympy as S
I=S.I
J2=S.Matrix([[0,1],[-1,0]])
J=S.diag(J2,J2)
G=S.diag(1,1,-1,-1)
# adjoint real rotations: signs and quarter rotations of axes
R=[S.diag(1,-1,-1),S.diag(-1,1,-1),S.diag(-1,-1,1),
   S.Matrix([[1,0,0],[0,0,-1],[0,1,0]]),
   S.Matrix([[0,0,1],[0,1,0],[-1,0,0]])]
a=S.symbols('a:9')
X=S.Matrix(3,3,a)
eq=[e for r in R for e in (r*X-X*r)]
M=S.linear_eq_to_matrix(eq,a)[0]
assert M.rank()==8
assert M.nullspace()[0]==S.eye(3).reshape(9,1)
# gamma4 from native source, proper pair-preserving mirror
gamma=S.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])
U=gamma*G
assert U*J*U.T==J
Q=S.diag(1,1,0,0);P=S.eye(4)-Q
assert U*Q*U.conjugate().T==P
assert (I*U)*(Q*J)*(I*U).T==-P*J
assert (-I*U)*(P*J)*(-I*U).T==-Q*J
print('actual Pauli rotation commutant rank 8/9; native mirror two-tag signs PASS')
