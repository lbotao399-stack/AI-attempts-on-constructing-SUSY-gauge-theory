"""Exact finite row/ratio and reserved-source ledger checks; synthetic data."""
from random import Random
import sympy as s
rng=Random(251)
for _ in range(90):
    n=rng.randrange(1,5); m=n+rng.randrange(1,5)
    L=s.Matrix(m,n,[s.Rational(rng.randrange(-5,6),7) for j in range(m*n)])
    if L.rank()!=n: continue
    f=s.Matrix(m,1,[s.Rational(rng.randrange(-5,6),9) for j in range(m)])
    A=L.T*L;j=L.T*f
    C=s.eye(n)+s.ones(n)/n
    mu=s.Matrix(n,1,[s.Rational(rng.randrange(-5,6),11) for j in range(n)])
    x=s.Matrix(n,1,[s.Rational(rng.randrange(-5,6),13) for j in range(n)])
    # x is standardized Z/sqrt(y); exact row normalization identity
    R=L*mu+f
    ell=A*mu+j
    assert ((L*(mu+x)+f).T*(L*(mu+x)+f))[0]==(R.T*R+2*ell.T*x+x.T*A*x)[0]
    q=(-ell.T*x+(x.T*(C.inv()-A)*x)/2)[0]
    assert -(R.T*R)[0]/2-(x.T*C.inv()*x)[0]/2+q == -((L*(mu+x)+f).T*(L*(mu+x)+f))[0]/2
    w=[s.Rational(rng.randrange(1,9),9) if rng.randrange(2) else s.Rational(0) for j in range(m)]
    K=s.Rational(rng.randrange(1,8),2)
    theta=s.Rational(1,16)/K
    used=[i for i in range(m) if w[i]]
    assert theta*K*max(w)<=s.Rational(1,4)
    mean=sum((w[i]*R[i]**2 for i in used),s.Rational(0))
    marked=sum((R[i]**2 for i in used),s.Rational(0))
    assert -marked/2+theta*K*mean <= -marked/4
    # Exact separation of physical mean row factors' exponents.
    assert -sum(R[i]**2 for i in range(m))/2 == -marked/2-sum((R[i]**2 for i in range(m) if i not in used),s.Rational(0))/2
print('PASS 90 exact selected row completion, ratio sign and single marked mean debit checks')
