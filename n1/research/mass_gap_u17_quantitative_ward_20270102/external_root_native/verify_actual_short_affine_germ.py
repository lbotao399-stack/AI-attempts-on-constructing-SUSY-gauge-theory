"""Exact finite affine source/mean correction, not native physical replay."""
from fractions import Fraction as F
import random
rng=random.Random(20270102)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def mv(a,b):return [dot(r,b) for r in a]
def tr(a):return list(map(list,zip(*a)))
def inv(a):
    n=len(a); a=[list(r)+[F(i==j) for j in range(n)] for i,r in enumerate(a)]
    for i in range(n):
        p=next(k for k in range(i,n) if a[k][i])
        a[i],a[p]=a[p],a[i]
        t=a[i][i];a[i]=[x/t for x in a[i]]
        for j in range(n):
            if j!=i:
                t=a[j][i];a[j]=[x-t*y for x,y in zip(a[j],a[i])]
    return [r[n:] for r in a]
for _ in range(600):
    # Different actual own windows for each physical coordinate.
    L=[[F(rng.randint(-4,4),5) for i in range(3)] for j in range(5)]
    L[:3]=[[F(int(i==j)) for i in range(3)] for j in range(3)]
    A=[[dot(x,y) for y in tr(L)] for x in tr(L)]
    W=[[0,1],[1,2],[0,2]]
    R=[]
    for i,ids in enumerate(W):
        B=inv([[A[x][y] for y in ids] for x in ids])
        col=[F(0)]*3
        for x,k in enumerate(ids): col[k]=B[x][ids.index(i)]
        R.append(col)
    # Rows contain the columns transposed. Deliberately not symmetric.
    E=[F(rng.randint(-8,8),7) for i in range(5)]
    p=[F(rng.randint(-8,8),7) for i in range(5)]
    pan=[F(rng.randint(-8,8),7) for i in range(5)]
    local={i for i in range(5) if rng.randrange(2)}
    select={i for i in range(5) if rng.randrange(2)}
    f=[(E[i]-p[i])/8 if i in select else F(0) for i in range(5)]
    fan=[f[i]+(p[i]-pan[i])/8 if i in local&select else f[i] for i in range(5)]
    assert all(fan[i]==(E[i]-pan[i])/8 for i in local&select)
    j=mv(tr(L),f);jan=mv(tr(L),fan)
    mu=[-x for x in mv(R,j)];muan=[-x for x in mv(R,jan)]
    assert [a-b for a,b in zip(muan,mu)]==[-x for x in mv(R,mv(tr(L),[a-b for a,b in zip(fan,f)]))]
    z=[F(rng.randint(-4,4),3) for _ in range(3)]
    cur=list(map(sum,zip(mv(L,[m+v for m,v in zip(mu,z)]),f)))
    can=list(map(sum,zip(mv(L,[m+v for m,v in zip(muan,z)]),fan)))
    assert [a-b for a,b in zip(can,cur)]==[a+b for a,b in zip(mv(L,[a-b for a,b in zip(muan,mu)]),[a-b for a,b in zip(fan,f)])]
    p2=pan
    f2=[(E[i]-p2[i])/8 if i in select else F(0) for i in range(5)]
    assert [f2[i]+(p2[i]-pan[i])/8 if i in local&select else f2[i] for i in range(5)]==f2
# Exact scalar example of clamp carry kink; this is NOT a claimed actual
# physical selected lattice counterexample. It shows why an unmasked
# analytic evaluator is not justified from the masked source alone.
t=F(1,4); eps=F(1,10000)
def carry(r):return min(F(1),t/r)*r
assert (carry(t)-carry(t-eps))/eps==1
assert (carry(t+eps)-carry(t))/eps==0
print('PASS 600 exact distinct-own-window affine source/mean/current corrections; exact clamp derivative witness (left 1, right 0)')
