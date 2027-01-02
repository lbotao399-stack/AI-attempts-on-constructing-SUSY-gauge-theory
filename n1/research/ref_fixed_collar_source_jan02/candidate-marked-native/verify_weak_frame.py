"""Exact flat SU(2) frame score/Hessian and normalized-center covariance checks."""
from fractions import Fraction as F
import sympy as S
import random
rng=random.Random(701)
checks=0
for n in range(2,13):
    H=2*S.eye(n-1)/n-2*S.ones(n-1,n-1)/n**2
    v=S.ones(n-1,1)
    assert H*v==S.Rational(2,n*n)*v;checks+=1
    if n>2:
        w=S.eye(n-1)[:,0]-S.eye(n-1)[:,1]
        assert H*w==S.Rational(2,n)*w;checks+=1
    # Exact directional quadratic sum with fixed center.
    x=[0]+[rng.randrange(-4,5) for _ in range(n-1)]
    assert (S.Matrix(x[1:]).T*H*S.Matrix(x[1:]))[0]==S.Rational(sum((a-b)**2 for a in x for b in x),n*n);checks+=1
def mul(a,b):
    a0,x,y,z=a;b0,u,v,w=b
    return (a0*b0-x*u-y*v-z*w,a0*u+x*b0+y*w-z*v,a0*v-x*w+y*b0+z*u,a0*w+x*v-y*u+z*b0)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
def randq():
    p=[F(rng.randrange(-4,5),rng.randrange(1,6)) for i in range(3)]
    t=sum(u*u for u in p)
    return ((1-t)/(1+t),*(2*u/(1+t) for u in p))
for n in [2,3,5,9]:
    h=[(F(1),F(0),F(0),F(0))]+[randq() for _ in range(n-1)]
    avg=tuple(sum(a[j] for a in h)/n for j in range(4))
    score=sum(1-mul(a,inv(b))[0] for a in h for b in h)/(n*n)
    assert score==1-sum(v*v for v in avg);checks+=1
    k=[randq() for _ in range(n)]
    hp=[mul(mul(k[0],h[j]),inv(k[j])) for j in range(n)]
    assert hp[0]==(F(1),F(0),F(0),F(0));checks+=1
    for i in range(n):
        for j in range(n):
            T=randq();Tp=mul(mul(k[i],T),inv(k[j]))
            old=mul(mul(h[i],T),inv(h[j]))
            new=mul(mul(hp[i],Tp),inv(hp[j]))
            assert new==mul(mul(k[0],old),inv(k[0]));checks+=1
print(f'PASS {checks} exact Hessian and center-normalized quaternion gauge-covariance checks.')
