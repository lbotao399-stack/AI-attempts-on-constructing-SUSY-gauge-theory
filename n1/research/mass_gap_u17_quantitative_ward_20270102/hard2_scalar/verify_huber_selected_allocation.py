"""Exact augmented-Schur and block-product fluctuation diagnostics.
Matrices synthetic rationals; no native physical cap claimed.
"""
from random import Random
import sympy as s
rng=Random(5219)
for _ in range(65):
    a=rng.randrange(1,5); f=rng.randrange(1,5); n=a+f
    L=s.Matrix(n,n,[s.Rational(rng.randrange(-4,5),5) for j in range(n*n)])
    H=L.T*L+s.eye(n)
    J=s.Matrix(n,1,[s.Rational(rng.randrange(-5,6),7) for j in range(n)])
    center=-H.inv()*J
    A=H[:a,:a]; F=H[:a,a:]; S=H[a:,a:]-F.T*A.inv()*F
    assert S.inv()==H.inv()[a:,a:]
    z=s.Rational(rng.randrange(1,9),3)
    ff=s.Matrix(f,1,[s.Rational(rng.randrange(-5,6),11) for j in range(f)])
    xx=s.Matrix(a,1,[s.Rational(rng.randrange(-5,6),13) for j in range(a)])
    u=ff-center[a:,:]; ac=center[:a,:]-A.inv()*F*u
    v=xx.col_join(ff); d=xx-ac
    assert ((v-center).T*H*(v-center))[0]==(d.T*A*d+u.T*S*u)[0]
    q=rng.randrange(1,6)
    B=s.Matrix(q,n,[s.Rational(rng.randrange(-4,5),5) for j in range(q*n)])
    dd=s.Matrix(q,1,[s.Rational(rng.randrange(-4,5),9) for j in range(q)])
    cm=B*ac.col_join(ff)+dd; m=B*center+dd
    K=B[:,a:]-B[:,:a]*A.inv()*F
    assert cm-m==K*u
    weights=[s.Rational(rng.randrange(8),12) for _ in range(q)]
    W=s.diag(*weights)
    # Rational norm majorant using ||S^-1||∞ and ||K||F².
    # For symmetric matrix the row sum dominates spectral norm.
    Sinv=S.inv()
    cap=max(sum(abs(Sinv[i,j]) for j in range(f)) for i in range(f))*sum(k*k for k in K)
    assert z*((cm-m).T*W*(cm-m))[0] <= cap*max(weights)*z*(u.T*S*u)[0]
print('PASS 65 exact augmented Schur identities and one weighted frozen mean cost')
for _ in range(100):
    n1=rng.randrange(1,5); n2=rng.randrange(1,5); n=n1+n2
    def covariance(m):
        D=s.Matrix(m,m,[s.Rational(rng.randrange(-3,4),6) for j in range(m*m)])
        return D.T*D+s.eye(m)
    C1=covariance(n1); C2=covariance(n2); C=s.diag(C1,C2)
    q=rng.randrange(1,7); B=s.Matrix(q,n,[s.Rational(rng.randrange(-4,5),8) for j in range(q*n)])
    w=[s.Rational(rng.randrange(10),10) for j in range(q)]
    W=s.diag(*w)
    trace=s.trace(W*B*C*B.T)
    assert trace==s.trace(W*B[:,:n1]*C1*B[:,:n1].T)+s.trace(W*B[:,n1:]*C2*B[:,n1:].T)
    Ccap=max(sum(abs(C[i,j]) for j in range(n)) for i in range(n))
    assert trace<=Ccap*sum(w[i]*sum(B[i,j]**2 for j in range(n)) for i in range(q))
print('PASS 100 exact shared-row product Gaussian trace-local budgets')
