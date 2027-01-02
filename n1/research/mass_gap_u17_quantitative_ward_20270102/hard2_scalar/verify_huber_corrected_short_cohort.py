from fractions import Fraction as F
from random import Random
from itertools import product, combinations, permutations
rng=Random(91837)
I=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def random_small_q():
    r=tuple(F(rng.randint(-5,5),40) for _ in range(3)); q=sum(x*x for x in r); d=1+q
    return ((1-q)/d,*(2*x/d for x in r))
for _ in range(1000):
    # Rational exact angular-half branch: q=s^2 and Re(s)>0.
    # The identity and total exterior-fallback branches are also checked.
    s=random_small_q(); R=random_small_q(); q=mul(s,s); V=mul(q,R)
    r=mul(inv(V),R); rhalf=mul(mul(inv(R),inv(s)),R)
    assert r==mul(rhalf,rhalf)
    for clip_q,clip_r in ((q,r),(s,rhalf),(I,I)):
        assert mul(clip_r,inv(R))==inv(mul(clip_q,R))
for _ in range(10000):
    L=rng.randrange(3,26,2); m=rng.randint(3,20); n=L*m
    x=tuple(rng.randint(-3*n,3*n) for _ in range(4)); a=tuple(rng.randint(-3*m,3*m) for _ in range(4))
    perm=list(range(4));rng.shuffle(perm);sgn=[rng.choice([-1,1]) for _ in range(4)]
    parent=lambda x:tuple((i+(L-1)//2)//L for i in x)
    tf=lambda x:tuple(sgn[i]*x[perm[i]]+L*a[i] for i in range(4))
    tc=lambda x:tuple(sgn[i]*x[perm[i]]+a[i] for i in range(4))
    assert parent(tf(x))==tc(parent(x))
    assert tuple(v%m for v in parent(tuple(v%n for v in tf(x))))==tuple(v%m for v in tc(parent(x)))
    j=rng.randrange(4); y=tuple(x[i]+(i==j) for i in range(4)); k=perm.index(j)
    X,Y=tf(x),tf(y); Z=X if sgn[k]>0 else Y
    assert tuple(Z[i]+(i==k) for i in range(4))==(Y if sgn[k]>0 else X)
    assert tuple(v-u for u,v in zip(parent(X),parent(Y)))==tuple(sgn[k]*(parent(y)[j]-parent(x)[j])*(i==k) for i in range(4))
# Exact finite connected ball cover check, 1D subcase of adjacency argument.
N=9; balls=[{(x+r)%N for r in (-1,0,1)} for x in range(N)]
covers=[]
for k in range(1,N+1):
    for inds in combinations(range(N),k):
        # ball cover connected by touching or overlap.
        seen={inds[0]}
        while True:
            nxt=seen|{i for i in inds if any(min((i-j)%N,(j-i)%N)<=3 for j in seen)}
            if nxt==seen:break
            seen=nxt
        if len(seen)==k:covers.append((k,set.union(*(balls[i] for i in inds))))
def cover(X):return min(k for k,C in covers if X<=C)
for bits in product((0,1),repeat=N):
    X={i for i in range(N) if bits[i]}
    if not X:continue
    c=cover(X)
    for i in X:
        for j in ((i-1)%N,(i+1)%N):
            assert c<=cover(X|{j})<=c+1
# Nilpotent even pair a and b, commuting with each other; exact exp and mask transfer.
def algmul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if not (i&j):c[i|j]=c.get(i|j,F(0))+x*y
    return {k:v for k,v in c.items() if v}
def exp_pair(x,y):return {0:F(1),1:x,2:y,3:x*y}
for _ in range(100):
    J=F(rng.randint(-9,9),7); x=F(rng.randint(-9,9),5); y=F(rng.randint(-9,9),3)
    for cs,cl in [(0,0),(1,0),(1,1)]:
        d=J*(cs-cl)
        assert algmul(exp_pair(x+d,y),exp_pair(-d,0))=={k:v for k,v in exp_pair(x,y).items() if v}
print('PASS 1000 exact quaternion inverse/clip branches; 10000 centered signed parent and stored-edge checks; all 511 finite cover subsets; 300 exact even-exponential mask restorations')
