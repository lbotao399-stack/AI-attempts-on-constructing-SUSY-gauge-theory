import sympy as S
from random import Random
rng=Random(220118)
def sym(A): return (A+A.T)/2
checks=0
for k in range(1,5):
 for trial in range(18):
    m=S.Rational(1,rng.randrange(2,10))
    ts=sorted(S.Rational(rng.randrange(0,8),13) for _ in range(k))
    T=S.diag(*[S.Matrix([[0,t],[-t,0]]) for t in ts])
    K=(m*S.eye(2*k)+T).inv()
    assert sym(K)==m*K*K.T
    rows=rng.randrange(1,2*k+2)
    B=S.Matrix(rows,2*k,[S.Rational(rng.randrange(-3,4),4) for _ in range(rows*2*k)])
    C=B*K*B.T
    D=(S.eye(rows)+C).inv()
    assert sym(D)==D*(S.eye(rows)+sym(C))*D.T
    assert (sym(D)-D*D.T).is_positive_semidefinite
    checks+=3
    for h in range(1,k+1):
      W=B[:,:2*h]
      kappa2=1/(m*m+ts[h-1]**2)
      assert (sym(C)-m*kappa2*W*W.T).is_positive_semidefinite
      # Matrix bound needs no observability: B may even be rank-deficient on top span.
      assert (sym(D)/(m*kappa2)-D*W*W.T*D.T).is_positive_semidefinite
      assert (S.eye(2*h)/(m*kappa2)-W.T*sym(D)*W).is_positive_semidefinite
      checks+=3
print(f'PASS: {checks} exact rational compressed accretive ultrasoft PSD checks')
