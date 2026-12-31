from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import factorial
from random import Random

rng=Random(1432)
K=6
ys=(-3,-2,-1,1,2,3)
probs=(F(1,12),F(1,6),F(1,4),F(1,4),F(1,6),F(1,12))
assert sum(probs)==1

@lru_cache(None)
def partitions(n):
    if n==0:return ((),)
    out=[]
    for t in partitions(n-1):
        out.append(t+((n-1,),))
        for j in range(len(t)):
            out.append(t[:j]+(t[j]+(n-1,),)+t[j+1:])
    return tuple(out)

def cumulant(fs):
    ans=F(0)
    @lru_cache(None)
    def moment(block):
        return sum(p*__import__('functools').reduce(lambda a,b:a*b,(fs[i][j] for i in block),F(1)) for j,p in enumerate(probs))
    for part in partitions(len(fs)):
        ans+=(-1)**(len(part)-1)*factorial(len(part)-1)*__import__('functools').reduce(lambda a,b:a*b,(moment(b) for b in part),F(1))
    return ans

def comp(n,k):
    if k==0:
        if n==0:yield ()
        return
    for a in range(1,n-k+2):
        for tail in comp(n-a,k-1):yield (a,)+tail

cases=0
for _ in range(12):
    P=[None]+[tuple(F(rng.randrange(-3,4))*y**j+F(rng.randrange(-3,4))*y**(j+2) for y in ys) for j in range(1,K+1)]
    # Important: coefficients fixed across y, not random per point.
    P=[None]
    A=[]
    for j in range(0,K+1):
        a=F(rng.randrange(-3,4));b=F(rng.randrange(-3,4))
        A.append(tuple(a*y**j+b*y**(j+2) for y in ys))
        if j:
            c=F(rng.randrange(-3,4));d=F(rng.randrange(-3,4))
            P.append(tuple(c*y**j+d*y**(j+2) for y in ys))
    num=[F(0)]*(K+1);den=num.copy()
    for yidx,p in enumerate(probs):
        e=[F(1)]+[F(0)]*K
        for n in range(1,K+1):
            e[n]=sum(j*P[j][yidx]*e[n-j] for j in range(1,n+1))/n
        for n in range(K+1):
            den[n]+=p*e[n]
            num[n]+=p*sum(A[j][yidx]*e[n-j] for j in range(n+1))
    q=[F(0)]*(K+1)
    for r in range(K+1):
        q[r]=num[r]-sum(den[r-j]*q[j] for j in range(r))
        rhs=F(0)
        for k in range(r+1):
            for j0 in range(r+1):
                for js in comp(r-j0,k):
                    rhs+=cumulant([A[j0]]+[P[j] for j in js])/factorial(k)
        assert rhs==q[r]
        if r%2: assert q[r]==0
        cases+=1

# Exact 4D finite-range stencil path powers: local geometry control only,
# not the actual gauge Hessian. Put temporal spin seam far from anchor.
steps=[((0,0,0,0),F(1,3))]
for mu in range(4):
    for sg in (-1,1):
        steps.append((tuple(sg if j==mu else 0 for j in range(4)),F(1,30)))
checks=0
for n in [9,13,17]:
    anchor=(n//2,)*4
    inf={(0,0,0,0):F(1)}
    tor={anchor:F(1)}
    for k in range(1,(n-1)//2):
        nxt={}
        for x,v in inf.items():
            for dx,w in steps:
                y=tuple(a+b for a,b in zip(x,dx));nxt[y]=nxt.get(y,0)+v*w
        inf=nxt
        nxt={}
        for x,v in tor.items():
            for dx,w in steps:
                raw=tuple(a+b for a,b in zip(x,dx));y=tuple(a%n for a in raw)
                # anti-periodic time seam at 0/n
                sg=-1 if raw[0]!=y[0] else 1
                nxt[y]=nxt.get(y,0)+sg*v*w
        tor=nxt
        lifted={tuple(a+b for a,b in zip(anchor,x)):v for x,v in inf.items()}
        assert all(0<=a<n for x in lifted for a in x)
        assert lifted==tor
        checks+=len(inf)
print(f'PASS: {cases} exact normalized cumulant/quotient coefficients through degree6, odd parity, {checks} exact nonwrapping signed seam stencil coefficients')
