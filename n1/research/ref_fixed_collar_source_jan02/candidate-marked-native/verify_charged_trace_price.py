from sympy import Matrix, eye, I, conjugate, trace, diag
from itertools import product
P=diag(1,1,0,0); Q=eye(4)-P
J=diag(Matrix([[0,1],[-1,0]]),Matrix([[0,1],[-1,0]]))
# Rational complex unitary mixes the grading blocks, so transpose differs
# from adjoint, testing both projected arm orientations.
U=Matrix([[3,0,4*I,0],[0,3,0,4*I],[4*I,0,3,0],[0,4*I,0,3]])/5
PP=U*P*U.H
QQ=eye(4)-PP
checks=0
for L,R in [(QQ,QQ.T),(PP.T,PP),(P,P),(Q,Q)]:
    for a,b,c,d in product(range(2),repeat=4):
        W=Matrix(4,4,lambda i,j:(i+2*j+1)*a+I*(i+j+1)*b+c*int(i==j)+d*int(bool(i<j)))
        M=L*J*R
        assert (L*L-L).is_zero_matrix and (R*R-R).is_zero_matrix
        assert L.H==L and R.H==R
        assert (trace(M.H*L*W*R)-trace(M.H*W)).expand()==0
        checks+=1
print(f'{checks} exact rational complex compression trace checks PASS')
