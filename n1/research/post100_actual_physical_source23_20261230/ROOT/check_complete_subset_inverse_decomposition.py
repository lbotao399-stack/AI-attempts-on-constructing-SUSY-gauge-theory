import sympy as S
from itertools import combinations
from random import Random
rng=Random(3223)
checks=0
# Reduced per-quaternion-pair representation; full covariance doubles each slot.
for n in range(2,7):
 for trial in range(9):
    m=S.Rational(rng.randrange(1,8),11)
    Z=S.Matrix(n,n,[rng.randrange(-3,4) for _ in range(n*n)])
    T=Z-Z.T; K=(m*S.eye(n)+T).inv()
    r=rng.randrange(1,min(n+1,5))
    U=S.Matrix(r,n,[S.Rational(rng.randrange(-3,4),4) for _ in range(r*n)])
    H=U*K*U.T; F=(S.eye(r)+H).det()
    K_A=(m*S.eye(n)+T+U.T*U).inv()
    total=K.copy(); scalar=S.Integer(1)
    for k in range(1,r+1):
     for I in combinations(range(r),k):
       X=U.extract(I,range(n)); h=X*K*X.T; p=h.det()
       assert p>=0;scalar+=p
       if p==0:
          assert X.rank()<k;checks+=2;continue
       KI=K-K*X.T*h.inv()*X*K
       assert X*KI==S.zeros(k,n)
       assert KI*X.T==S.zeros(n,k)
       assert (KI-K).rank()<=k
       C=S.Matrix.hstack(*X.nullspace()) if k<n else S.zeros(n,0)
       if C.cols:
          expected=C*(C.T*(m*S.eye(n)+T)*C).inv()*C.T
          assert KI==expected
       else:assert KI==S.zeros(n)
       total+=p*KI
       checks+=5
    assert scalar==F
    assert total==F*K_A
    checks+=2
print(f'PASS: {checks} exact rational complete-subset Pf determinant/inverse/compression/rank identities')
