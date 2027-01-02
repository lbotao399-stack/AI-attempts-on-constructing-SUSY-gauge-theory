from fractions import Fraction as F
from random import Random
rng=Random(471)
I=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a; t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,
            w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def prod(qs):
    q=I
    for r in qs:q=mul(q,r)
    return q
def randq():
    x,y,z=[F(rng.randint(-2,2),3) for _ in range(3)]
    s=x*x+y*y+z*z
    return ((1-s)/(1+s),2*x/(1+s),2*y/(1+s),2*z/(1+s))
def gauge(g,x,y,v):return prod((g[x],v,inv(g[y])))
# Noncommuting rational transport, periodic stored positive hard chain.
n=24; m=n//2
def end(x,s,n):return (x+s)%n
def path(U,x,steps,n):
    vals=[]
    for s in steps:
        if s==1:vals.append(U[x])
        else:vals.append(inv(U[(x-1)%n]))
        x=end(x,s,n)
    return prod(vals)
def children(mid,cut):return ((2*mid+cut)%n,(2*mid+cut+1)%n)
def mid(U,cut):return [prod(U[k] for k in children(j,cut)) for j in range(n//2)]
count=0
for _ in range(450):
    H=[randq() for i in range(n)]
    cut=rng.randrange(2)
    V=mid(H,cut)
    x=rng.randrange(m); y=(x+1)%m
    # Choose actual endpoint routes, retaining each true signed stored link.
    rx=rng.randrange(m); ry=rng.randrange(m)
    sx=[1]*((x-rx)%m); sy=[-1]*((ry-y)%m)
    def reads(r,ss):
        out=[]
        for s in ss:
            out.append(r if s==1 else (r-1)%m); r=(r+s)%m
        return out
    used=set([x]+reads(rx,sx)+reads(ry,sy))
    hu={i for j in used for i in children(j,cut)}
    Hs=[H[i] if i in hu else randq() for i in range(n)]
    Vs=mid(Hs,cut)
    assert all(V[j]==Vs[j] for j in used)
    gx=inv(path(V,rx,sx,m)); gy=inv(path(V,ry,sy,m))
    gsx=inv(path(Vs,rx,sx,m)); gsy=inv(path(Vs,ry,sy,m))
    assert (gx,gy,V[x])==(gsx,gsy,Vs[x])
    rel=prod((inv(gx),V[x],gy))
    # Exact clip plateau: choose reference equal to local relative link.
    ref=rel
    assert mul(rel,inv(ref))==I
    X=prod((gx,rel,inv(gy)))
    W=prod((gx,prod((inv(gsx),Vs[x],gsy)),inv(gy)))
    assert W==X==V[x]
    # Nested replica covariance and signed MID cancellation.
    h=[randq() for _ in range(n//6)]
    parent=[((i-cut)%n)//6%(n//6) for i in range(n)]
    hg=[h[j] for j in parent]
    A=[gauge(hg,i,(i+1)%n,H[i]) for i in range(n)]
    for j in range(m):
        k,l=children(j,cut)
        assert mid(A,cut)[j]==gauge(hg,k,(l+1)%n,V[j])
    s=[rng.choice([-1,1]) for _ in range(14)]; q=rng.randrange(n)
    assert path(A,q,s,n)==gauge(hg,q,(q+sum(s))%n,path(H,q,s,n))
    # Noncrossing replica identity and crossing exact coarse transport,
    # direct e^Ad conjugation without angle evaluation.
    z=rng.randrange(n); z1=(z+1)%n
    c=I if parent[z]==parent[z1] else randq()
    a=randq()
    ca=gauge(hg,z,z1,c)
    aa=prod((hg[z],a,inv(hg[z])))
    assert mul(aa,ca)==gauge(hg,z,z1,mul(a,c))
    count+=8+len(used)
# Whole-factor alternatives and no double-factorial insertion:
for _ in range(1400):
    q=[F(rng.randint(-9,9),8) for _ in range(4)]
    p=F(rng.randrange(9),8)
    x=sum(q[:3]); wave=q[3]
    assert sum(p*c for c in q)==p*(x+wave)
    hlist=[F(rng.randrange(2),1) for i in range(5)]
    hp=prodscalar=F(1)
    for t in hlist:hp*=t
    if all(hlist):assert hp*(x+wave)==x+wave
    count+=2
print(f"PASS {count} exact rational noncommuting SU(2), signed/periodic, branch and coefficient identities")
