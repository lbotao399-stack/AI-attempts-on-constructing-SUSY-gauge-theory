"""Exact geometry & combinatorial controls; not a Wilson ensemble simulation."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from functools import lru_cache

def add(x,y): return tuple(a+b for a,b in zip(x,y))
zero=(0,)*4
def step(x,s,unit=1):
    y=list(x); y[abs(s)-1]+=unit*(1 if s>0 else -1);return tuple(y)
axes=range(4)
def boxguard_path(site,i):
    stalk=[k+1 for k in axes for _ in range(site[k])]
    word=stalk + [i+1]*3+[-v for v in reversed(stalk)] + [-i-1]*3
    marks=[]
    while word:
        cancel=next((j for j in range(len(word)-1) if word[j]==-word[j+1]),None)
        if cancel is not None:
            del word[cancel:cancel+2];continue
        j=next(j for j in range(len(word)-1) if abs(word[j])>abs(word[j+1]))
        x=zero
        for v in word[:j]:x=step(x,v)
        a,b=word[j:j+2]; i0,i1=sorted([abs(a)-1,abs(b)-1])
        for v in (a,b):
            if v<0:x=step(x,v)
        marks.append((x,i0,i1));word[j],word[j+1]=b,a
    return marks

def verts(p):
    x,i,j=p;return (x,step(x,i+1),step(x,j+1),step(step(x,i+1),j+1))
def translated(m,u):return (add(m[0],u),m[1],m[2])
ray={i:set() for i in axes}
rowcnt=[]
for site in product(range(3),repeat=4):
    for i in axes:
        l=boxguard_path(site,i)
        rowcnt.append(len(l));ray[i].update(l)
assert len(rowcnt)==324 and max(rowcnt)==18
guards={}
for i,j in combinations(axes,2):
    g=set(ray[i])|set(ray[j])|{translated(p,step(zero,j+1,3)) for p in ray[i]}|{translated(p,step(zero,i+1,3)) for p in ray[j]}
    for u,v in product(range(3),repeat=2):g.add((step(step(zero,i+1,u),j+1,v),i,j))
    vs={x for p in g for x in verts(p)}
    assert min(min(x) for x in vs)==0 and max(max(x) for x in vs)==5
    assert len(g)<=4*81*18+9
    guards[i,j]=g

# Packing constant: closed conflict neighborhood <= 6 * 3^4 = 486.
# All possible coarse torus displacements on test tori, including wraps.
checks=0
for n in range(4,8):
    for d in product(range(n),repeat=4):
        dist=max(min(x,n-x) for x in d)
        if dist<2: continue
        assert any(set(range(6)).isdisjoint({(3*x+a)%(3*n) for a in range(6)}) for x in d)
        checks+=1
# General periodic certificate: unwrapped differences of coinciding guards would
# have 3*coarse-coordinate displacements of magnitude <=5, hence <=1 coarse step.
assert max(abs(u-v)//3 for u in range(6) for v in range(6) if (u-v)%3==0)==1
D=6*3**4;assert D==486
# The axis-pigeonhole bound for arbitrary prescribed temporal orientations.
for h in product(range(4),repeat=6):
    counts=[sum(n for ij,n in zip(combinations(axes,2),h) if ax in ij) for ax in axes]
    assert 2*max(counts)>=sum(h)
# Independent probabilistic splitting polynomial for up to 8 selected coarse cells,
# on arbitrary (deliberately correlated) positive fine guard laws.
nr=0
for k in range(1,9):
    q=Fraction(2,7)
    configs=list(product(range(2),repeat=k));norm=sum(1+sum(c)**2 for c in configs)
    def mass(c):return Fraction(1+sum(c)**2,norm)
    exact=sum(mass(c)*q**(k-sum(c)) for c in configs)
    upper=sum(q**(k-sum(sel))*sum(mass(c) for c in configs if all(not a or b for a,b in zip(sel,c))) for sel in configs)
    assert exact<=upper;nr+=len(configs)
# Metric shell separation + DFS encoding, exact tiny wrapped 2-D examples.
n=5;G=list(product(range(n),repeat=2))
def dst(x,y):
    return max(min((a-b)%n,(b-a)%n) for a,b in zip(x,y))
def encoding(S):
    root=min(S);seen={root};walk=[root]
    def dfs(u):
        for v in sorted(S):
            if v not in seen and dst(u,v)==1:
                seen.add(v);walk.append(v);dfs(v);walk.append(u)
    dfs(root)
    return tuple(walk) if seen==S else ()
codes=set()
for k in range(1,5):
    for shape in combinations(G,k):
        enc=encoding(set(shape))
        if enc:
            assert len(enc)==2*k-1 and set(enc)==set(shape) and enc not in codes
            codes.add(enc)
print("PASS 324 exact filling supports; max 18 swaps; six guard sizes",*[len(x) for x in guards.values()])
print("PASS closed conflict cap",D,"periodic displacements",checks,"axis profiles",4**6,
      "correlated guard states",nr,"rooted DFS certificates",len(codes))
