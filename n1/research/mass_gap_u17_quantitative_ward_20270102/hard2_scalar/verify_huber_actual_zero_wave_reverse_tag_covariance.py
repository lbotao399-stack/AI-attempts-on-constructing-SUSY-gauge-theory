# Exact small finite tag/conditional-law analogues. Gaussian polynomial
# moments themselves were independently tested in previous packet.
from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(20270102)
def exp(w,f):return sum((a*f(i) for i,a in enumerate(w)),F(0))
def cov(w,f,g):return exp(w,lambda i:f(i)*g(i))-exp(w,f)*exp(w,g)
for _ in range(500):
    raw=[rng.randrange(1,8) for i in range(8)]
    nu=[F(a,sum(raw)) for a in raw]
    k=[]
    A=[]; B=[]
    for i in range(8):
        w=[rng.randrange(1,8) for j in range(5)]
        k.append([F(a,sum(w)) for a in w])
        A.append([F(rng.randrange(-8,9),rng.randrange(1,8)) for j in w])
        B.append([F(rng.randrange(-8,9),rng.randrange(1,8)) for j in w])
    mA=[exp(k[i],lambda j:A[i][j]) for i in range(8)]
    mB=[exp(k[i],lambda j:B[i][j]) for i in range(8)]
    whole=exp(nu,lambda i:exp(k[i],lambda j:A[i][j]*B[i][j]))-exp(nu,mA.__getitem__)*exp(nu,mB.__getitem__)
    assert whole==exp(nu,lambda i:cov(k[i],A[i].__getitem__,B[i].__getitem__))+cov(nu,mA.__getitem__,mB.__getitem__)
    c=F(rng.randrange(-8,9)); e=F(1,31); M=max(map(abs,mB))
    a=[c+e*F(rng.randrange(-9,10),9) for i in nu]
    assert abs(cov(nu,a.__getitem__,mB.__getitem__))<=2*e*M
# Uniform pre-eligibility law differs from weighting its variable-dependent likelihood:
# fixed input rows normalize separately; moving input can pick the high diagonal.
l=[[F(3,2),F(1,2)],[F(1,2),F(3,2)]]
assert all(sum(row)/2==1 for row in l)
assert sum(l[i][i] for i in range(2))/2==F(3,2)
# Conditional-on-admission can correlate disjoint independent keys.
w=[F(1,4)]*4
assert cov(w,lambda i:i//2,lambda i:i%2)==0
w_cond=[F(1,2),F(0),F(0),F(1,2)]
assert cov(w_cond,lambda i:i//2,lambda i:i%2)==F(1,4)
print('PASS 500 exact ordered total covariance and root smallness checks, reverse likelihood and admission counterexamples')
