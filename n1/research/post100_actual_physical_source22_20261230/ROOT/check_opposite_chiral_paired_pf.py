import sympy as S
from itertools import product
J=S.Matrix([[0,1],[-1,0]])
checks=0
for chi,chip in product([-1,1],repeat=2):
 G=S.diag(chi*S.eye(2),chip*S.eye(2)); JJ=S.diag(J,J)
 for a,b,u,v in product(range(-2,3),repeat=4):
    V=S.Matrix([[u,v],[-v,u]])
    K=S.BlockMatrix([[a*S.eye(2),V],[chi*chip*V.T,b*S.eye(2)]]).as_explicit()
    A=K*JJ*G
    assert A.T==-A
    pf=A[0,1]*A[2,3]-A[0,2]*A[1,3]+A[0,3]*A[1,2]
    assert chi*chip*pf==a*b-chi*chip*(u*u+v*v)
    assert V.det()==S.trace(V*V.T)/2
    checks+=3
print(f'PASS: {checks} exact integer quaternionic paired Pf/chirality/cross-norm identities')
