from fractions import Fraction as Q
from random import Random
from itertools import combinations,product,permutations
from functools import lru_cache
from math import factorial
r=Random(138274)
def sub(m):
    s=m
    while True:
        yield s
        if s==0: break
        s=(s-1)&m
def mul(A,B):
    out={}
    for i,x in A.items():
        for j,y in B.items():
            if i&j: continue
            out[i|j]=out.get(i|j,Q(0))+x*y
    return out
def add(A,B):
    out=A.copy()
    for i,x in B.items(): out[i]=out.get(i,Q(0))+x
    return out
def scale(A,c): return {i:c*x for i,x in A.items()}
def inv(A,k):
    b=A[0]
    X=scale({i:x for i,x in A.items() if i},-1/b)
    s={0:Q(1)}
    p=s
    for j in range(k):
        p=mul(p,X); s=add(s,p)
    return scale(s,1/b)
@lru_cache(None)
def partitions(n):
    if not n: return (((),),) if False else ((),)
    out=[]
    for ps in partitions(n-1):
        out.append(ps+((n-1,),))
        for i,b in enumerate(ps):
            out.append(ps[:i]+(b+(n-1,),)+ps[i+1:])
    return tuple(out)
def cum(w,args):
    z=sum(w)
    out=Q(0)
    for ps in partitions(len(args)):
        v=Q((-1)**(len(ps)-1)*factorial(len(ps)-1))
        for b in ps:
            v*=sum(w[j]*prod(args[i][j] for i in b) for j in range(len(w)))/z
        out+=v
    return out
def prod(a):
    p=Q(1)
    for x in a:p*=x
    return p
for _ in range(120):
    k=r.randint(0,5); n=1<<k
    w=[Q(r.randint(1,7)) for j in range(3)]
    A=[[Q(r.randint(-3,3),3) for i in range(k)] for j in w]
    F=[{s:Q(r.randint(-5,5),4) for s in range(n)} for j in w]
    N={}; D={}
    for j in range(len(w)):
        e={s:prod(A[j][i] for i in range(k) if (s>>i)&1) for s in range(n)}
        D=add(D,scale(e,w[j])); N=add(N,scale(mul(F[j],e),w[j]))
    direct=mul(N,inv(D,k)).get(n-1,Q(0))
    response=0
    for T in range(n):
        args=[[F[j][T] for j in range(len(w))]]+[[A[j][i] for j in range(len(w))] for i in range(k) if not ((T>>i)&1)]
        response+=cum(w,args)
    assert direct==response
for _ in range(300):
    k=r.randint(1,8); n=1<<k
    f=[Q(r.randint(-9,9),3) for i in range(n)]
    mob=[sum((-1)**((s^t).bit_count())*f[t] for t in sub(s)) for s in range(n)]
    assert all(sum(mob[s] for s in sub(t))==f[t] for t in range(n))
for k in range(1,9):
    for mask in range(1<<k):
        c=Q(sum((-1)**((s^((1<<k)-1)).bit_count()+(mask&(~s)).bit_count()) for s in range(1<<k)),1<<k)
        assert c==(mask==(1<<k)-1)
# Actual 4D disjoint plaquette geometry and sign-axis symmetry, exact parity masks.
def edge(p,axis,sign):
    q=list(p); q[axis]+=sign
    q=tuple(q)
    return (p,axis) if sign==1 else (q,axis),q
def plaquette(p,a,b,sa=1,sb=1):
    out=[]; cur=p
    for axis,sign in ((a,sa),(b,sb),(a,-sa),(b,-sb)):
        e,cur=edge(cur,axis,sign);out.append(e)
    assert cur==p
    return out
def transform(p,perm,sgn):
    q=[0]*4
    for a in range(4):q[perm[a]]=sgn[a]*p[a]
    return tuple(q)
rotations=[(p,s) for p in permutations(range(4)) for s in product((-1,1),repeat=4)]
for R in (2,5,8):
    anchors=list(product(range(-3*((R-2)//3),3*((R-2)//3)+1,3),repeat=4))
    k=len(anchors); marks={(x,0):i for i,x in enumerate(anchors)}
    assert k==(2*((R-2)//3)+1)**4
    seen=set()
    for x in anchors:
        verts=set(p for p,a in plaquette(x,0,1))
        assert not (seen&verts);seen|=verts
    full=(1<<k)-1; positives=0
    for perm,sgn in rotations:
        parity=0
        for x in anchors:
            for e in plaquette(transform(x,perm,sgn),perm[0],perm[1],sgn[0],sgn[1]):
                if e in marks:parity^=1<<marks[e]
        positives+=parity==full
    assert positives>0
# Exact tree census and bound on a small ring (two bond types/site is a subcase).
def trees(n):
    if n==2:
        yield [(0,1)];return
    for seq in product(range(n),repeat=n-2):
        deg=[1]*n
        for v in seq:deg[v]+=1
        E=[]
        for v in seq:
            i=next(i for i in range(n) if deg[i]==1)
            E.append((i,v));deg[i]-=1;deg[v]-=1
        E.append(tuple(i for i in range(n) if deg[i]==1))
        yield E
N=3; marks=[(x,a) for x in range(N) for a in range(2)]
def dist(a,b):return min(abs(a-b),N-abs(a-b))
for k in range(4):
    ts=list(trees(k+2));assert len(ts)==(k+2)**k
    Rsum=Q(0);K=2*sum(Q(1,2)**dist(0,x) for x in range(N))
    for y in range(N):
        for S in combinations(marks,k):
            pts=[0,y]+[e[0] for e in S]
            Rsum+=sum(Q(1,2)**sum(dist(pts[i],pts[j]) for i,j in E) for E in ts)
    assert Rsum<=Q((k+2)**k,factorial(k))*K**(k+1)
print("PASS 120 normalized distinct-score/direct-derivative +300 Mobius +510 Walsh +1152 actual signed-axis plaquette-pattern +4 tree-census controls")
