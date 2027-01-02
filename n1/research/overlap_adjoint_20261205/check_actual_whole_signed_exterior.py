from fractions import Fraction as F
from itertools import chain
import random
rng=random.Random(20270102)

def sign(w):
    assert len(set(w))==len(w)
    return (-1)**sum(a>b for i,a in enumerate(w) for b in w[i+1:])
def wedge(a,b):
    if set(a)&set(b): return 0,()
    w=a+b
    return sign(w),tuple(sorted(w))
def add(out,k,v):
    out[k]=out.get(k,0)+v
    if out[k]==0: del out[k]
def mul(a,b):
    out={}
    for x,v in a.items():
        for y,w in b.items():
            s,k=wedge(x,y)
            if s:add(out,k,s*v*w)
    return out
def prod(ds):
    out={():F(1)}
    for d in ds:out=mul(out,d)
    return out
def sym(w):
    if not w:return {():F(1)}
    i,*tail=w
    out=mul({(i,):F(1)},sym(tail))
    for j,x in enumerate(tail):
        if i//2==x//2 and i%2!=x%2:
            for k,v in sym(tail[:j]+tail[j+1:]).items():
                add(out,k,(-1)**j*v/2)
    return out
# Distinct signed physical input positions. In the selected record the
# original first open or first paired position is fixed; each skipped
# surviving open in a first-pair call contributes a minus sign.
def records(w,pairs):
    if not w:return ([],[],1)
    i=w[0]; tail=w[1:]
    o,p,s=records(tail,pairs)
    if i not in pairs:return ([i]+o,p,s)
    j=pairs[i]
    # mate may be a lower position only in the recursive case where it
    # is not yet contracted. Compute original first-pair on tail opens.
    if j<i:return ([i]+o,p,s)
    assert j in o
    k=o.index(j)
    return (o[:k]+o[k+1:],[(i,j)]+p,s*(-1)**k)
def scale(a,q):return {k:v*q for k,v in a.items() if v*q}
def mono(w):
    if len(set(w)) != len(w):return {}
    s,k=wedge((),tuple(w))
    return {k:F(s)} if s else {}

for case in range(1000):
    # Distinct physical signed coordinates, mixed globally interleaved.
    own={i:rng.randrange(3) for i in range(12)}
    modes=[2*i+j for i in own for j in range(2)]
    blocks=[]
    for i in range(rng.randrange(1,6)):
        c=rng.randrange(3); pool=[m for m in modes if own[m//2]==c]
        if pool:blocks.append((c,[rng.choice(pool) for _ in range(2*rng.randrange(1,3))]))
    raw=list(chain.from_iterable(w for _,w in blocks))
    loc=[sym(list(chain.from_iterable(w for c,w in blocks if c==a))) for a in range(3)]
    assert sym(raw)==prod(loc)
    # For each actual nonzero component comparison basis choose one;
    # pick disjoint prior input signed slots, and preserve actual marks.
    C=[rng.choice(list(d)) if d else () for d in loc]
    if any(not d for d in loc):continue
    avail=[m for m in modes if m not in set(chain.from_iterable(C))]
    A=[tuple(sorted(m for m in avail if own[m//2]==c and rng.random()<.4)) for c in range(3)]
    allA=sorted(chain.from_iterable(A));allC=sorted(chain.from_iterable(C))
    inp=allA+allC
    positions={m:i for i,m in enumerate(inp)}
    owner=lambda i:own[inp[i]//2]
    localpos=[[i for i in range(len(inp)) if owner(i)==c] for c in range(3)]
    pairs={}
    for lp in localpos:
        lp=lp.copy();rng.shuffle(lp)
        while len(lp)>=2 and rng.random()<.7:
            a,b=lp.pop(),lp.pop();pairs[a]=b;pairs[b]=a
    oo,pp,sg=records(list(range(len(inp))),pairs)
    localrecords=[records(lp,pairs) for lp in localpos]
    epsA=sign(tuple(chain.from_iterable(A)))
    epsC=sign(tuple(chain.from_iterable(C)))
    # The original input sort is A then C. All C are even.
    assert all(len(c)%2==0 for c in C)
    epsIn=sign(tuple(positions[m] for c in range(3) for m in A[c]+C[c]))
    assert epsIn==epsA*epsC
    ooLocal=list(chain.from_iterable(x[0] for x in localrecords))
    epsO=sign(tuple(ooLocal))
    sgLocal=1
    for x in localrecords:sgLocal*=x[2]
    assert sg==epsIn*epsO*sgLocal
    # Output relabeling may collide within one component: test exact
    # word equality without divisions. Include even numbered post pairs.
    targets={i:4*owner(i)+rng.randrange(4) for i in oo}
    post=[[4*c+rng.randrange(4),4*c+rng.randrange(4)] for c in range(3)]
    g=scale(mono(tuple(chain.from_iterable(post))+tuple(targets[i] for i in oo)),sg)
    l=prod(scale(mono(tuple(post[c])+tuple(targets[i] for i in lr[0])),lr[2]) for c,lr in enumerate(localrecords))
    assert g==scale(l,epsIn)
print("PASS 1000 exact rational whole comparison and selected-record exterior cases")
