# Exact finite-rank complex-linear reasoning tested over rational real slices.
from fractions import Fraction as Q
from itertools import product
import random
rng=random.Random(20270102)
I=list(range(3))
def eps(a,b,c):
    if len({a,b,c})<3:return 0
    return 1 if (a,b,c) in [(0,1,2),(1,2,0),(2,0,1)] else -1
def d(k,a,b,c,e):
    return int((a==b and c==e) if k==0 else (a==c and b==e) if k==1 else (a==e and b==c))
def p1(x):
    v=sum(eps(*p)*x[p] for p in product(I,repeat=3))/6
    return {p:v*eps(*p) for p in product(I,repeat=3)}
def p2(x):
    v=[sum(d(k,*p)*x[p] for p in product(I,repeat=4)) for k in I]
    w=[v[k]/6-sum(v)/30 for k in I]
    return {p:sum(w[k]*d(k,*p) for k in I) for p in product(I,repeat=4)}
def action(x,O):
    rank=len(next(iter(x))); keys=list(x)
    # Contract one tensor axis at a time to keep exact tests small.
    for axis in range(rank):
        y={}
        for p in keys:
            y[p]=sum(O[p[axis]][j]*x[p[:axis]+(j,)+p[axis+1:]] for j in I)
        x=y
    return x
O=[[Q(3,5),Q(-4,5),Q(0)],[Q(4,5),Q(3,5),Q(0)],[Q(0),Q(0),Q(1)]]
for k in I:
    for l in I:
        assert sum(d(k,*p)*d(l,*p) for p in product(I,repeat=4))==(9 if k==l else 3)
for rank,P in [(3,p1),(4,p2)]:
    for _ in range(40):
        X={p:Q(rng.randrange(-100,101),7) for p in product(I,repeat=rank)}
        Y=P(X)
        assert P(Y)==Y and action(Y,O)==Y and P(action(X,O))==Y
        assert sum(map(abs,Y.values())) <= Q(27,5)*sum(map(abs,X.values()))
print("PASS 80 exact rational rank-3/4 invariant-projection, idempotence, covariance and absolute-price checks.")
