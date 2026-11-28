from itertools import combinations,product
from math import prod
import random
N=6
V=list(product(range(N),repeat=3)); P=[]; kinds=[]
def up(x,d):
    a=list(x);a[d]=(a[d]+1)%N;return tuple(a)
for x in V:
    for k in combinations(range(3),2):
        a,b=k; P.append(frozenset([(x,a),(x,b),(up(x,a),b),(up(x,b),a)]));kinds.append(k)
S=[];T=[];edges=sorted({e for p in P for e in p})
for i,j in combinations(range(len(P)),2):
    common=P[i]&P[j]
    if common:
        assert len(common)==1
        S.append((i,j,next(iter(common)),tuple(sorted(P[i]^P[j]))))
    else:T.append((i,j))
assert len(P)==len(edges)==648 and len(S)==3888 and len(T)==205740
assert sum(kinds[i]==kinds[j] for i,j,*_ in S)==1296
noX=set()
for p in P:
    for k in range(1,5):noX.update(combinations(sorted(p),k))
assert len(noX)==648+3888+2592+648
R=random.Random(160)
for k in range(5):
    # SU(2) half trace u=x/4; z=3 chi_2(u) by fusion.
    x={e:(4 if k==0 else R.choice([-4,-2,0,2,4])) for e in edges}
    z={e:3*(a*a//4-1) for e,a in x.items()}
    X=[prod(x[e] for e in p) for p in P]
    shared=[prod(x[e] for e in y) for _,_,c,y in S]
    direct=sum(prod(z[e] for e in s) for s in noX)
    direct+=sum(X[i]*X[j] for i,j in T)
    direct+=sum(y*(1+z[c]) for (_,_,c,_),y in zip(S,shared))
    q=sum(prod(1+z[e] for e in p)-1-3*(sum(z[e] for e in p)//4)
          -128*prod(1+z[e]//3 for e in p) for p in P) if k==0 else None
    # Multiply every term by 4 to retain individual singleton fractions.
    q4=sum(4*prod(1+z[e] for e in p)-4-3*sum(z[e] for e in p)
           -512*prod(1+z[e]//3 for e in p) for p in P)
    assert 4*direct==2*sum(X)**2+q4-4*sum(y*(3+z[c]//3) for (_,_,c,_),y in zip(S,shared))
print("PASS exact N6 counts (1296 coplanar, 2592 perpendicular); native full character formula equals four-moment receiver on 5 exact fields")
