from collections import Counter
from itertools import product
from fractions import Fraction
from random import Random
rng=Random(8219)
def add(v,s):
    a,b=s
    return tuple(x+(b if i==a else 0) for i,x in enumerate(v))
def move(v,word):
    for s in word:v=add(v,s)
    return v
def neg(word):return [(i,-s) for i,s in word[::-1]]
def canon(n,v):
    z=[((x+n//2)%n)-n//2 for x in v]
    return [(i,1 if x>0 else -1) for i,x in enumerate(z) for _ in range(abs(x))]
def cur(n,v,word):
    out=Counter()
    for s in word:
        w=add(v,s)
        base=v if s[1]>0 else w
        out[(tuple(x%n for x in base),s[0])]+=s[1]
        v=w
    return out
def accumulate(dst,src,sign=1):
    for x,c in src.items():dst[x]+=sign*c
def clean(c):return {x:y for x,y in c.items() if y}
def incidence(n,v,axis):
    root=(0,0,0,0)
    w=canon(n,v)+[(axis,1)]+neg(canon(n,add(v,(axis,1))))
    current=cur(n,root,w)
    r=max(abs(((x+n//2)%n)-n//2) for x in v)
    assert len(w)<=9*(1+r)
    original=w[:]
    hits=[]
    for end in reversed(range(1,len(w))):
        for i in range(end):
            if w[i][0]>w[i+1][0]:
                p=move(root,w[:i]); a,b=w[i:i+2]
                q=[a,b]+neg([b,a])
                hits.append((p,q,'square'))
                w[i:i+2]=[b,a]
    # Each axis-sorted run: cancel inverse steps, then split remaining winding.
    for i in range(4):
        s=sum(b for a,b in w if a==i)
        assert s%n==0
        for _ in range(abs(s)//n):
            hits.append((root,[(i,1 if s>0 else -1)]*n,'wind'))
    got=Counter()
    for p,q,typ in hits:accumulate(got,cur(n,p,q))
    assert clean(got)==clean(current),(n,v,axis,original,hits,clean(got),clean(current))
    assert len(hits)<=4*(9*(1+r)+1)**2
    for p,q,typ in hits:
        rad=n if typ=='wind' else max(abs(((x+n//2)%n)-n//2) for x in p)
        assert rad<=9*r+10
    # exact comparison after arbitrary rational link potentials and ordered degree2
    def val(c):return sum(Fraction((sum((i+1)*x for i,x in enumerate(e[0]))+13*e[1])%37-18,11)*x for e,x in c.items())
    direct=val(current)
    vals=[val(cur(n,p,q)) for p,q,_ in hits]
    assert sum(vals)==direct
    assert sum(a*b for a in vals for b in vals)==direct*direct if len(vals)<20 else sum(vals)*sum(vals)==direct*direct
    return len(hits),sum(t=='wind' for _,_,t in hits)
cnt=total=wind=0
for n in [2,3,4,5,7,8,19]:
    vs=list(product(range(n),repeat=4)) if n<=4 else [tuple(rng.randrange(n) for _ in range(4)) for j in range(250)]
    for v in vs:
        for a in range(4):
            h,w=incidence(n,v,a);cnt+=1;total+=h;wind+=w
print('PASS',cnt,'rooted link identities,',total,'ordered occurrences,',wind,'winding occurrences; ordered quadratic replay exact')
