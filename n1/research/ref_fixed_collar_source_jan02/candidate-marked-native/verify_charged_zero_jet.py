from sympy import Matrix, zeros, eye, diag, I
from itertools import product
# The physical grading and its two selected spin blocks, before the actual identity color factor.
G=diag(1,1,-1,-1)
J=diag(Matrix([[0,1],[-1,0]]),Matrix([[0,1],[-1,0]]))
P=diag(0,0,1,1)
Q=eye(4)-P
count=0
for b,k,l,a,c,d,e in product(range(2), repeat=7):
    R=Q if b else P
    other=eye(4)-R
    # V0 arbitrary skew unused block; V1 arbitrary off-diagonal, as required by parity.
    V0=other*J*other*(k+I*l)
    X=Matrix([[a,c],[d,e]])
    V1=Matrix.vstack(Matrix.hstack(zeros(2),X),Matrix.hstack(X.T,zeros(2)))
    D=Matrix.vstack(Matrix.hstack(zeros(2),I*X),Matrix.hstack(-I*X.T,zeros(2)))
    assert G*V0*G==V0 and G*V1*G==-V1 and V0.T==-V0 and V1.T==V1
    assert R*V0==zeros(4) and V0*R==zeros(4)
    # The actual tag product has opposite-momentum transpose on one arm.
    first=(D*V0*R+R*V1*R-R*V0*D.T) if b else (-D.T*V0*R+R*V1*R+R*V0*D)
    assert first==zeros(4)
    count+=1
print(f'{count} exact complex-integer projected first-jet checks PASS')
