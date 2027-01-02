"""Exact integer CAR compression and rational orthogonal minor diagnostics."""
from fractions import Fraction as F
import itertools, random, math
rng=random.Random(41032)
def evalword(w,n):
    out={}
    for ket in range(1<<n):
        state=ket;sgn=1
        for i,rm in reversed(w):
            occupied=(state>>i)&1
            if occupied != rm:
                sgn=0;break
            sgn*=(-1)**((state&((1<<i)-1)).bit_count())
            state ^= 1<<i
        if sgn:out[state,ket]=sgn
    return out
empty=(); c=(0,); a=(1,); ca=(0,1);ac=(1,0)
append={None:(None,None),empty:(c,a),c:(None,ca),a:(ac,None),ca:(c,None),ac:(None,a)}
def compress(w,n):
    parity=sum(x[0]>y[0] for k,x in enumerate(w) for y in w[k+1:])%2
    ans=[]
    for i in range(n):
        st=empty
        for j,rm in w:
            if j==i:st=append[st][rm]
        if st is None:return 0,()
        ans.extend((i,b) for b in st)
    return (-1)**parity,tuple(ans)
def add(d,w,c,n):
    for k,v in evalword(w,n).items():d[k]=d.get(k,0)+c*v
def clean(d):return {k:v for k,v in d.items() if v}
for n in (1,2,3):
    cases=0
    if n==1:words=itertools.chain.from_iterable(itertools.product([(0,0),(0,1)],repeat=l) for l in range(12))
    elif n==2:words=itertools.chain.from_iterable(itertools.product(list(itertools.product(range(n),range(2))),repeat=l) for l in range(7))
    else:words=(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(30))) for k in range(1500))
    for w in words:
        s,v=compress(w,n)
        assert evalword(w,n)==({k:s*x for k,x in evalword(v,n).items()} if s else {})
        assert len(v)<=len(w)
        if s:assert sum(1-2*b for _,b in w)==sum(1-2*b for _,b in v)
        cases+=1
    print('exact words',n,cases)
for rep in range(60):
    n=3; bank={}; orig={}; positive=F(0); q=F(3,2)
    for k in range(120):
        w=tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(15)))
        coeff=F(rng.randrange(-5,6),2**rng.randrange(8))
        if sum(1-2*b for _,b in w)%4:continue # literal P4
        s,u=compress(w,n);add(orig,w,coeff,n)
        if s:bank[u]=bank.get(u,0)+s*coeff
        positive+=abs(coeff)*q**len(w)
    comp={}
    for u,z in bank.items():add(comp,u,z,n)
    assert clean(orig)==clean(comp)
    assert sum(abs(z)*q**len(u) for u,z in bank.items())<=positive
def det(a):
    n=len(a)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*math.prod(a[i][p[i]] for i in range(n)) for p in itertools.permutations(range(n)))
# rational orthogonal rotations from rational unit quaternion (normalized integer norm)
for _ in range(50):
    w,x,y,z=(rng.randrange(-8,9) for _ in range(4));N=w*w+x*x+y*y+z*z
    if not N:continue
    A=[[F(w*w+x*x-y*y-z*z,N),F(2*(x*y-w*z),N),F(2*(x*z+w*y),N)],
       [F(2*(x*y+w*z),N),F(w*w-x*x+y*y-z*z,N),F(2*(y*z-w*x),N)],
       [F(2*(x*z-w*y),N),F(2*(y*z+w*x),N),F(w*w-x*x-y*y+z*z,N)]]
    assert det(A)==1
    for k in range(4):
        for i in itertools.combinations(range(3),k):
            for j in itertools.combinations(range(3),k):assert abs(det([[A[a][b] for b in j] for a in i]))<=1
print('PASS 60 actual mod4 coefficient banks/positive compression and 50 rational SO(3) block minors')
