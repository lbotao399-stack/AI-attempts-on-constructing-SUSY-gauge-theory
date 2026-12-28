"""Exact low relative invariant blocks for PR #1103. Standard library only."""
from collections import defaultdict
from itertools import product
from math import comb
from fractions import Fraction
def multi(n): return [(i,n-i) for i in range(n+1)]
def spl(a):
    for i in range(a[0]+1):
        for j in range(a[1]+1):
            yield (i,j),(a[0]-i,a[1]-j),comb(a[0],i)*comb(a[1],j)
def zclean(d): return {k:v for k,v in d.items() if v}
def rank(cols):
    piv={}
    for w in cols:
        w={k:Fraction(v) for k,v in w.items() if v}
        while w:
            k=min(w)
            if k not in piv:
                p=w[k];piv[k]={l:v/p for l,v in w.items()};break
            p=w[k]
            for l,v in piv[k].items(): w[l]=w.get(l,0)-p*v
            w=zclean(w)
    return len(piv)
def coc(A,B):
    v=defaultdict(int)
    for u,w,k in spl(A):v[u+w+B]+=k
    for u,w,k in spl(B):
        v[A+u+w]-=k
        v[u+A+w]-=k
    return zclean(v)
def row(j):
    cols=[coc(a,b) for k in range(1,j+1) for a in multi(k) for b in multi(j-k)]
    n=len(cols);r=rank(cols);assert n-r==2*j
    return n,r,n-r
# Polynomial: key (tuple of even derivative multiindices and integer powers,
# tuple of distinct odd derivative multiindices in lexicographic order).
# Laurent powers only allowed for t_0, as in the localized axis complex.
def add(*vs):
    v=defaultdict(int)
    for w in vs:
        for k,c in w.items():v[k]+=c
    return zclean(v)
def scale(v,c): return zclean({k:c*a for k,a in v.items()})
def mono(e=(),o=(),c=1):
    w=defaultdict(int)
    for a,n in e:w[a]+=n
    if len(set(o))!=len(o):return {}
    s=(-1)**sum(a>b for i,a in enumerate(o) for b in o[i+1:])
    return { (tuple(sorted(zclean(w).items())),tuple(sorted(o))) : c*s}
def mul(a,b):
    return add(*(mono(e+f,o+p,v*w) for (e,o),v in a.items() for (f,p),w in b.items()))
zero=(0,0);e1=(1,0);e2=(0,1)
def T(a=zero,n=1):return mono(((a,n),))
def X(a):return mono(o=(a,))
def shift(a,i):return a[:i]+(a[i]+1,)+a[i+1:]
def der(a,i):
    ans=[]
    for (e,o),v in a.items():
        for t,n in e:
            ans.append(mono(e+((t,-1),(shift(t,i),1)),o,v*n))
        for k,t in enumerate(o):
            ans.append(mono(e,o[:k]+(shift(t,i),)+o[k+1:],v))
    return add(*ans)
def jet(a,A):
    for i,n in enumerate(A):
        for _ in range(n):a=der(a,i)
    return a
s=mul(X(e1),X(e2))
c=add(mul(X(e1),T(e2)),scale(mul(X(e2),T(e1)),-1))
def D(a):
    ans=[]
    for (e,o),v in a.items():
        for t,n in e:
            ans.append(scale(mul(jet(mul(c,T(n=-1)),t),mono(e+((t,-1),),o)),v*n))
        # odd slot sign from preceding odd generators only, move even factors free.
        for k,t in enumerate(o):
            assert t!=zero
            ans.append(scale(mul(mono(e,o[:k]),mul(jet(mul(s,T(n=-1)),t),mono(o=o[k+1:]))),v*(-1)**k))
    return add(*ans)
def J(i):return mul(T(),X([e1,e2][i]))
for j in range(1,7):
    inp=[jet(J(i),A) for A in multi(j-1) for i in range(2)]
    vals=[D(a) for a in inp]
    for A in multi(j-1):
        for i in range(2):
            a=inp[multi(j-1).index(A)*2+i]
            assert D(a)==jet(s,shift(A,i))
    assert rank(inp)==2*j and rank(vals)==j+1
    inc=[jet(c,A) for A in multi(j-2)] if j>=2 else []
    assert len(inc)==j-1 and rank(inc)==j-1 and all(not D(a) for a in inc)
    print("h1 j",j,"delta ambient/rank/H",row(j),"incoming",len(inc),"outgoing",rank(vals))
inp=[mul(T(n=3),X(a)) for a in multi(1)]
assert rank(inp)==2 and rank([D(a) for a in inp])==2
for i,a in enumerate(inp):
    # multi(1) order is y then x
    assert D(a)==der(mul(T(n=2),s),1-i)
print("h3 j1 2 outgoing 2")
inp=[mul(T(n=3),X(a)) for a in multi(2)]+[mul(T(n=2),mul(X(a),T(b))) for a,b in product(multi(1),repeat=2)]
assert rank(inp)==7 and rank([D(a) for a in inp])==6
target=mul(T(n=2),c)
assert not D(target)
assert D(T(n=4))==scale(target,4)
print("h3 j2 7 incoming 1 outgoing 6")
assert not D(s)
print("PASS")