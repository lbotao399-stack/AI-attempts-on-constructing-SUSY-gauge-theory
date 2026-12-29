import sympy as S
from random import Random
rng=Random(1916)
checks=0
# Rational exact finite algebra: nested contraction rows, determinant ratio and Woodbury.
for n in range(3,8):
 for trial in range(10):
    M=S.Matrix(n,n,[rng.randrange(-2,3) for _ in range(n*n)])
    H=(M.T*M+S.eye(n))/S.Integer(n*n*4+1)
    B=S.eye(n)
    mu=S.Rational(1,11); mp=S.Rational(1,7)
    Ls=(H+B.T*B+mp*S.eye(n)).det()/(H+B.T*B+mu*S.eye(n)).det()
    prod=S.Integer(1)
    while B.rows>1:
        k=B.rows; A=S.Matrix(k-1,k,[rng.randrange(-2,3) for i in range(k*(k-1))])/S.Integer(3*k)
        C=S.eye(k)-A.T*A; B2=A*B
        assert C.is_positive_definite
        assert (B.T*B-B2.T*B2).is_positive_semidefinite
        ms=[]
        for v in (mu,mp):
            K=H+B.T*B+v*S.eye(n); G=B*K.inv()*B.T; D=S.eye(k)-C*G
            direct=H+B2.T*B2+v*S.eye(n)
            assert direct.det()==K.det()*D.det()
            assert direct.inv()==K.inv()+K.inv()*B.T*D.inv()*C*B*K.inv()
            assert direct.inv().trace()>=K.inv().trace()
            ms.append(D.det()); checks+=3
        prod*=ms[1]/ms[0]
        B=B2
    Le=(H+B.T*B+mp*S.eye(n)).det()/(H+B.T*B+mu*S.eye(n)).det()
    assert Le==Ls*prod
    assert prod>=1
    checks+=2
print(f'PASS: {checks} exact rational nested positive-penalty determinant/Woodbury/trace checks')
