"""Exact finite periodic cochain and rooted scalar recovery checks."""
from random import Random
from itertools import product
from fractions import Fraction as F
rng=Random(20270102)
def rev(w):return [(a,-s) for a,s in w[::-1]]
def end(x,w,n):
    z=list(x)
    for a,s in w:z[a]=(z[a]+s)%n
    return tuple(z)
def path(x,y,n):
    w=[]
    for a in range(4):
        d=(y[a]-x[a])%n
        if 2*d>=n:d-=n # actual negative tie shortest lift
        w += [(a,1 if d>=0 else -1)]*abs(d)
    assert end(x,w,n)==y
    return w
def reads(x,w,n):
    for a,s in w:
        if s<0:x=end(x,[(a,-1)],n)
        yield (x,a),s
        if s>0:x=end(x,[(a,1)],n)
def integ(x,w,b,n): return sum(s*b[e] for e,s in reads(x,w,n))
def based(u,e,n):
    x,a=e;y=end(x,[(a,1)],n)
    return path(u,x,n)+[(a,1)]+rev(path(u,y,n))
def occ(w,n):
    out=[]; fuel=len(w)**2
    while True:
        i=next((i for i in range(len(w)-1) if w[i][0]>w[i+1][0]),None)
        if i is None:break
        fuel-=1;assert fuel>=0
        a,b=w[i:i+2];out.append(w[:i]+[a,b,(a[0],-a[1]),(b[0],-b[1])]+rev(w[:i]))
        w=w[:i]+[b,a]+w[i+2:]
    for a in range(4):
        k=sum(s for aa,s in w if aa==a);assert k%n==0
        out += [[(a,1 if k>=0 else -1)]*n for _ in range(abs(k)//n)]
    return out
cnt=wind=scalar=0
for n in (3,4,5,6):
  sites=list(product(range(n),repeat=4)); links=list(product(sites,range(4)))
  for _ in range(15):
    u=rng.choice(sites)
    b=[{e:rng.randrange(-50,51) for e in links} for c in range(3)]
    g=[{x:rng.randrange(-50,51) for x in sites} for c in range(3)]
    test=rng.sample(links,80); raw={}; projected={}
    for e in test:
        w=based(u,e,n); ls=occ(w,n); assert end(u,w,n)==u
        wind+=sum(len(v)==n and len({a for a,s in v})==1 for v in ls)
        for c in range(3):
            bb=b[c];x,a=e;y=end(x,[(a,1)],n)
            v=integ(u,w,bb,n)
            assert v==integ(u,path(u,x,n),bb,n)+bb[e]-integ(u,path(u,y,n),bb,n)
            assert v==sum(integ(u,p,bb,n) for p in ls)
            bg={key:bb[key]+g[c][end(key[0],[(key[1],1)],n)]-g[c][key[0]] for key,_s in reads(u,w,n)}
            assert v==integ(u,w,bg,n)
            raw[e,c]=v;projected[e,c]=sum(integ(u,p,bb,n) for p in ls);cnt+=1
    # Generic signed root-wise invariant scalar on the recovered link variables.
    val=0; repaired=0
    for _ in range(100):
        e,f=rng.sample(test,2);a=F(rng.randrange(-7,8),rng.randrange(1,8))
        val+=a*sum(raw[e,c]*raw[f,c] for c in range(3))
        repaired+=a*sum(projected[e,c]*projected[f,c] for c in range(3))
    assert val==repaired;scalar+=1
print(f'PASS {cnt} exact native-geometry gradient/occurrence reads, {wind} full winding records, {scalar} signed rooted quadratic checks')
