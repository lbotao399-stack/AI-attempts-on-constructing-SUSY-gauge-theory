from itertools import permutations,product
from collections import Counter
from fractions import Fraction as F
from random import Random
rand=Random(13)
n=0
for L,J in [(3,2),(5,3),(3,6)]:
    R=(J+3)*L-1
    draws=[tuple(tuple(rand.randrange(L) for _ in range(4)) for _ in range(J)) for _ in range(20)]
    offset=lambda d:tuple(sum(a[k]-(L-1)//2 for a in d) for k in range(4))
    for p,s in product(permutations(range(4)),product((-1,1),repeat=4)):
        def g(x):
            y=[0]*4
            for i in range(4): y[p[i]]=s[i]*x[i]
            return tuple(y)
        def gdraw(d):
            return tuple(tuple(a[p.index(k)] if s[p.index(k)]>0 else L-1-a[p.index(k)] for k in range(4)) for a in d)
        for x in product((-R,0,R),repeat=4):
            assert all(-R<=u<=R for u in g(x))
            assert all(x[i]==s[i]*g(x)[p[i]] for i in range(4))
            n+=1
        for d in draws:
            assert offset(gdraw(d))==g(offset(d))
            n+=1
d=Counter(sum(x)-2 for x in product(range(3),repeat=2))
assert d==Counter({-2:1,-1:2,0:3,1:2,2:1})
q=[(F(1),F(0),F(0),F(0)),(F(3,5),F(4,5),F(0),F(0)),
   (F(4,5),F(0),F(3,5),F(0)),(F(12,13),F(0),F(0),F(5,13)),(F(0),F(1),F(0),F(0))]
conj=lambda x:(x[0],)+tuple(-v for v in x[1:])
sumq=lambda vals:tuple(sum(a[k] for a in vals)/9 for k in range(4))
allw=sumq([q[sum(x)] for x in product(range(3),repeat=2)])
push=tuple(sum(F(d[i-2],9)*q[i][k] for i in range(5)) for k in range(4))
assert push==allw
neg=sumq([conj(q[sum(x)]) for x in product(range(3),repeat=2)])
assert neg==conj(push) and sum(v*v for v in push)==sum(v*v for v in neg)>0
print(f'PASS: {n} signed literal -1 patch and ordered draw checks; exact pushforward mean and reversed quaternion norm')
