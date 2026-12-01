"""Exact two-arc arithmetic and one-slice dual, preserving contact."""
import sympy as S
from itertools import product
q=S.Rational
L=S.diag(3,2,1)
H=S.Matrix([[0,1,1],[1,0,0],[0,0,-1]])
D=S.Matrix([[0,1,-1],[-1,0,2],[1,-2,0]])
# D,H need to commute in the physical bare Haar/CAR tensor product.
K=S.kronecker_product(L,S.eye(3))
J=S.kronecker_product(D,S.eye(3))
h=S.kronecker_product(S.eye(3),H)
assert J*h==h*J and h*K==K*h
A=S.MutableDenseMatrix(K+S.eye(9))
A[0,4]=A[4,0]=1  # joint dressing; no requirement to commute with D.
assert J*A*h==A*J*h+(J*A-A*J)*h
assert h*A*J==J*h*A-h*(J*A-A*J)
# Adopt a two-cell spatial mask on one original positive trace.
T=S.Matrix([[5,1,1],[1,4,0],[1,0,3]])
N=9; t=3; den=S.trace(T**N)
Q=S.Matrix([[0,1,2],[1,0,3],[2,3,1]])
X=S.diag(1,1,-1)
C=[ S.trace(S.diag(*[int(i==g) for i in range(3)])*X*T**t*Q*T**(N-t))
    for g in range(3)]
f=S.diag(*[S.sign(c) for c in C])
assert S.trace(f*X*T**t*Q*T**(N-t))==sum(abs(c) for c in C)
lhs=sum(abs(c) for c in C)**2
rhs=S.trace(T**N*Q*Q)*den
assert lhs<=rhs
for a,b,j in product((1,2,3), (1,2,3), range(10)):
    assert a**(9-j)*b**j<=q(9-j,9)*a**9+q(j,9)*b**9
print("Exact opposite coherent contacts, conditioned one-slice TV dual and both-arc arithmetic checks pass.")
# An independent bounded spectator at three actual distinct times:
# each source factor uses half the total heat after splitting short arc.
N=12;t=4
Bt=S.diag(1,0,1)
U=S.Matrix([[0,1,2],[1,0,3],[2,3,1]])
V=S.Matrix([[1,1,0],[1,0,2],[0,2,0]])
def hs2(A): return S.trace(A.T*A)
for r1,r2 in ((4,4),(3,5),(5,3),(2,6),(6,2)):
    A=T**r1*U*T**(N//2-r1)
    B=T**(N//2-r2)*V*T**r2
    v=S.trace(Bt*A*B)
    assert v==S.trace(Bt*T**r1*U*T**t*V*T**r2)
    assert v*v<=hs2(A)*hs2(B)
    assert hs2(A)<=S.trace(T**N*U*U) and hs2(B)<=S.trace(T**N*V*V)
print("Five exact three-mark HS splits with a distinct spectator slice pass.")
