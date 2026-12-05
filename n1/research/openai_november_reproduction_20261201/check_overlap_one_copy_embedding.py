"""Exact finite spin, Grassmann antisymmetrization and odd-reflection identities."""
import sympy as s
I=s.eye(4); O=s.zeros(4); i=s.I; rt=s.sqrt(2)
gamma=[
 s.Matrix([[0,0,0,-i],[0,0,-i,0],[0,i,0,0],[i,0,0,0]]),
 s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
 s.Matrix([[0,0,-i,0],[0,0,0,i],[i,0,0,0],[0,-i,0,0]]),
 s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
chir=s.diag(1,1,-1,-1)
J=s.Matrix([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
C=J.inv()*chir
assert C.T==-C and C.adjoint()*C==I and C.conjugate().inv()==-C
assert all(g.T*C==-C*g for g in gamma)
X=I.row_join(i*I)/rt
Y=(-C).row_join(i*C)/rt
U=X.col_join(Y)
count=0
for g in gamma:
    D_Theta=(O.row_join(g.T)).col_join(g.row_join(O))
    M_Theta=(C*g).row_join(O).col_join(O.row_join(C*g))
    assert s.simplify(U.conjugate().inv()*D_Theta*U)==M_Theta
    assert M_Theta.conjugate()*M_Theta==s.eye(8)
    count+=128
for a in range(4):
    for b in range(a+1,4):
        A=s.zeros(4);A[a,b]=1;A[b,a]=-1
        D=C.inv()*A
        signed=Y.T*D*X
        assert s.simplify(signed-signed.T)==s.diag(A,A)
        count+=64
x=s.Rational(1,3)
assert s.Matrix([[1,x],[x,1]]).det()>0
assert s.Matrix([[1,1/x],[1/x,1]]).det()<0
print(count+2,"exact spin, reflection, action and inverse-weight entries")
