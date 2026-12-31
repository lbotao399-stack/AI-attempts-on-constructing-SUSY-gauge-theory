from fractions import Fraction as F
from random import Random
import sympy as S
rng=Random(143)
# Exact anchored score Hessian, vector coordinates.
for _ in range(300):
    n=rng.randrange(2,40)
    v=[(F(0),)*3]+[tuple(F(rng.randrange(-10,11),7) for _ in range(3)) for _ in range(n-1)]
    pair=sum(sum((x-y)**2 for x,y in zip(a,b)) for a in v for b in v)/n**2
    v2=sum(sum(x*x for x in a) for a in v)
    assert pair>=F(2,n*n)*v2
    total=tuple(sum(a[i] for a in v) for i in range(3))
    assert pair==F(2,n)*v2-F(2,n*n)*sum(x*x for x in total)
# Finite perturbation/gap and Hessian payment algebra.
for _ in range(500):
    C=F(rng.randrange(1,20),5); E=F(rng.randrange(1,40),7)
    err=F(rng.randrange(0,6),10); v2=C*E/(1-err)
    assert v2/(2*C)<=E
    k=F(1,2*C); priceerr=k/4; H=E/2-priceerr*v2
    beta=F(rng.randrange(1,90),7); P=beta*k/8
    assert beta*H-P*v2>=beta*k/8*v2
# Weighted Hessian finite harmonic proxy (not actual October/PDE test).
# H=I + weighted discrete Laplacian, positive gap 1. Verify Schur
# weighted error and weighted inverse bound exactly on rational systems.
for n in range(3,12):
    for origin in range(n):
        H=S.eye(n)
        for i in range(n-1):
            a=S.Rational(rng.randrange(1,4),10)
            H[i,i]+=a; H[i+1,i+1]+=a; H[i,i+1]-=a; H[i+1,i]-=a
        w=[S.Rational(11,10)**abs(i-origin) for i in range(n)]
        E=S.Matrix(n,n,lambda i,j:H[i,j]*(w[i]/w[j]-1))
        rs=max(sum(abs(E[i,j]) for j in range(n)) for i in range(n))
        cs=max(sum(abs(E[i,j]) for i in range(n)) for j in range(n))
        assert rs<=S.Rational(1,4) and cs<=S.Rational(1,4)
        b=S.zeros(n,1);b[origin]=1
        x=H.inv()*b
        weighted=S.Matrix([w[i]*x[i] for i in range(n)])
        assert (weighted.T*weighted)[0]<=S.Rational(16,9)
        z=S.Matrix([S.Rational(rng.randrange(-5,6),7) for _ in range(n)])
        assert abs((z.T*E*z)[0])<=S.Rational(1,4)*(z.T*z)[0]
# True finite conditioning/restoration algebra; arbitrary common latent V
# and positive conditionals, averaged truncation exits equal actual joint.
for _ in range(100):
    V=range(3); X=range(4); Y=range(2)
    W={(v,x,y):F(rng.randrange(1,30)) for v in V for x in X for y in Y}
    total=sum(W.values()); E=F(0); joint=F(0)
    for v in V:
        Zv=sum(W[v,x,y] for x in X for y in Y)
        for y in Y:
            zvy=sum(W[v,x,y] for x in X)
            exit=sum(W[v,x,y] for x in (2,3))/zvy
            E+=Zv/total*zvy/Zv*exit
            joint+=sum(W[v,x,y] for x in (2,3))/total
            f=lambda x:F(x-2)
            actual=sum(W[v,x,y]*f(x) for x in X)/zvy
            truncated=sum(W[v,x,y]*f(x) for x in (0,1))/sum(W[v,x,y] for x in (0,1))
            assert abs(actual-truncated)<=4*exit
    assert E==joint
print('PASS 300 anchored frame Hessians, 500 perturbation/price reserves, 63 finite weighted harmonic matrix controls, 100 true finite restoration tower checks')
