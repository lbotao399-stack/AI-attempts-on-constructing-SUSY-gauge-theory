from fractions import Fraction as F
import sympy as S
from random import Random
rng=Random(142)
def rot(r,i,j,t):
    Q=S.eye(r); c=S.Rational(1-t*t,1+t*t); s=S.Rational(2*t,1+t*t)
    Q[i,i]=Q[j,j]=c; Q[i,j]=-s; Q[j,i]=s
    return Q
checks=0
for r in range(2,6):
    for trial in range(14):
        ts=sorted(rng.sample(range(0,15),r))
        A=S.kronecker_product(S.diag(*ts),S.eye(2))
        T=S.zeros(4*r)
        T[:2*r,2*r:]=A; T[2*r:,:2*r]=-A.T
        q1=S.eye(r); q2=S.eye(r)
        for _ in range(5):
            i,j=rng.sample(range(r),2); q1=q1*rot(r,i,j,rng.randint(1,3)); q2=q2*rot(r,i,j,rng.randint(1,3))
        Q=S.diag(S.kronecker_product(q1,S.eye(2)),S.kronecker_product(q2,S.eye(2)))
        assert Q.T*Q==S.eye(4*r)
        U=Q.T*T*Q
        for k in range(min(5,2*r)):
            removed=set(rng.sample(range(2*r),k))
            ids=[i for i in range(4*r) if i//2 not in removed]
            C=U.extract(ids,ids)
            m=S.Rational(1,7); mp=S.Rational(2,3)
            d0=(C+m*S.eye(len(ids))).det(); d1=(C+mp*S.eye(len(ids))).det()
            assert d0>0 and d1>0
            holes=2*k+(2 if k%2 else 0)
            orig=sorted(t for t in ts for _ in range(4))
            R=S.prod((mp**2+t*t)/(m**2+t*t) for t in orig[holes:])
            if k%2:
                assert C.rank()<=len(ids)-2
                R*= (mp/m)**4
            assert (d1/d0)**2>=R
            checks+=1+(k%2)
print(f'PASS: {checks} exact rational compressed-chiral paired-hole rank/likelihood checks')
