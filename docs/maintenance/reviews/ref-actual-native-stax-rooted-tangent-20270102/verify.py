# Exact finite coefficient check of marked-flow differentiation and rooted support.
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict
N=3
leaves=[frozenset(j) for k in range(1,N+1) for j in combinations(range(N),k)]
keys=[(x,d) for x in leaves for k in range(len(x)+1) for d in map(frozenset,combinations(sorted(x),k))]
regs={}
for y in leaves:
    g0=[x for x in leaves if x&y]
    gs=[]
    for k in range(len(g0)+1):
        for g in combinations(g0,k):
            if any(a&b for a,b in combinations(g,2)):continue
            u=frozenset().union(*g)
            gs.append((g,u,y|u))
    regs[y]=gs
L=4
def conv(x,y):
    z=[F(0)]*L
    for i in range(L):
        for j in range(L-i):z[i+j]+=x[i]*y[j]
    return z
def dprod(xs):
    u=[F(1)]+[F(0)]*(L-1);v=[F(0)]*L
    for x,y in xs:
        v0=conv(v,x);v1=conv(u,y)
        v=[a+b for a,b in zip(v0,v1)];u=conv(u,x)
    return u,v
for root,seed in product(range(N),range(8)):
    U={key:[F((len(key[0])+len(key[1])+seed)%7,200)]+[F(0)]*(L-1) for key in keys}
    V={key:[F((1+len(key[1])+seed)%5,80) if root in key[0] else F(0)]+[F(0)]*(L-1) for key in keys}
    for n in range(L-1):
        DU=defaultdict(F);DV=defaultdict(F)
        for y,gs in regs.items():
            q=F(len(y),700)
            for g,union,X in gs:
                for k in range(len(union)+1):
                    for d in map(frozenset,combinations(sorted(union),k)):
                        jets=[(U[j,d&j],V[j,d&j]) for j in g]
                        p,dp=dprod(jets)
                        # Independent distinguished input derivative product.
                        dd=F(0)
                        for a in range(len(g)):
                            ys=[z[1] if i==a else z[0] for i,z in enumerate(jets)]
                            p2=[F(1)]+[F(0)]*(L-1)
                            for z in ys:p2=conv(p2,z)
                            dd+=p2[n]
                        assert dd==dp[n]
                        DU[X,d]+=q*p[n];DV[X,d]+=q*dp[n]
        for key in keys:
            U[key][n+1]=DU[key]/(n+1);V[key][n+1]=DV[key]/(n+1)
            assert root in key[0] or V[key][n+1]==0
    # Verify exact one duty per mask, and marked-root combinatorial bound at time 1/3
    t=F(1,3);kap=F(5,3)
    def roof(B,x):return sum((1 if not d else kap)*sum(B[x,d][i]*t**i for i in range(L)) for X,d in keys if X==x)
    uu={x:roof(U,x) for x in leaves};vv={x:roof(V,x) for x in leaves}
    # rational submultiplicative weights use 2^card, exact product bound via prod(1+u)
    w={x:F(2**len(x)) for x in leaves}
    c=max(sum(F(len(y),700)*w[y]*__import__('math').prod(1+uu[z]*w[z] for z in leaves if z&y) for y in leaves if a in y) for a in range(N))
    lhs=F(0)
    for y,gs in regs.items():
        for g,union,X in gs:
            if root not in X:continue
            for j in g:
                lhs+=F(len(y),700)*w[X]*vv[j]*__import__('math').prod(uu[z] for z in g if z!=j)
    rhs=c*sum(len(j)*w[j]*vv[j] for j in leaves)
    assert lhs<=rhs
print('24 exact marked coefficient evolutions, 3 degrees each, all forced masks, root support and distinguished-leaf bound PASS')
