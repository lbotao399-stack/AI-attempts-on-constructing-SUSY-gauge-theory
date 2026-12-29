import sympy as S
from random import Random
rng=Random(1716025)
checks=0
for n in range(2,6):
 for trial in range(16):
    m=S.Rational(rng.randrange(1,6),23)
    X=S.Matrix(n,n,[S.Rational(rng.randrange(-3,4),7) for _ in range(n*n)])
    T=S.BlockMatrix([[S.zeros(n),X],[-X.T,S.zeros(n)]]).as_explicit()
    K=(m*S.eye(2*n)+T).inv()
    k=min(2*n-2,2*rng.randrange(1,n))
    ids=rng.sample(range(2*n),k)
    # Orthogonal true selected rows with exact known Gram diagonal.
    scales=[S.Rational(rng.randrange(1,8),7) for _ in ids]
    U=S.diag(*scales)*S.eye(2*n).extract(ids,range(2*n))
    gamma=min(x*x for x in scales); j=scales.index(min(scales))
    p=(U*K*U.T).det()
    V=U.extract([i for i in range(k) if i!=j],range(2*n))
    p0=(V*K*V.T).det()
    assert p>=0 and p0>=0 and p<=gamma*p0/m
    C=S.eye(2*n)-U.T*(U*U.T).inv()*U
    KI=K-K*U.T*(U*K*U.T).inv()*U*K
    assert C*KI*C==KI
    assert C*T*KI==C-m*KI
    b=S.Integer(2*n); W=U*T/b
    assert (T*KI-C+m*KI-U.T*(U*U.T).inv()*b*W*KI)==S.zeros(2*n)
    assert W*K*U.T==(U*U.T-m*U*K*U.T)/b
    # Re(WKW†)=m WKK†W† and exact scaling with T on both ends.
    assert (W*K*W.T+(W*K*W.T).T)/2==m*W*K*K.T*W.T
    checks+=6
print(f'PASS: {checks} exact rational low derivative row/cofactor/compressed kinetic identities')
