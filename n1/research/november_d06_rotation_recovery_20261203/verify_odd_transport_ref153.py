"""Adversarial, independent finite checks for the R153 conditional implication.
No simulation of the actual Wilson law / estimate of its transmission.
"""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
from random import Random
import sys

pins = {
  "near_angular_window.md":"42dd68ec970da91dcce4d638c9515416465b43cd",
  "pressure_moment_dictionary151.md":"a67f28be5e27527231a960e25045ab0da32dbaed",
  "pressure_rank152.md":"e3379c542eac7df2a4ca0b26ff87fb98b0435b38",
  "replica_seam151.md":"c19ba555723f149a20d7c32ae2a0d05fbd909601",
  "replica_routing152.md":"8fd60d0008fe61625f560c90957e5d18fd47f431",
  "smeared_transmission152.md":"6477cbb79e9d750b019c049837e52a179d270468",
}
for fn, expected in pins.items():
    b=(Path(sys.argv[1])/fn).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==expected

# Conditional covariance toy, with a larger exterior NOT invariant under J.
obs=[]
for k,i,j in product(range(4),(-1,1),(-1,1)):
    m=((1,0),(0,1),(-1,0),(0,-1))[k]
    obs.append(((k,i,j),(3*m[0]+2*i,3*m[1]+2*j)))
def cond(keep):
    D={}
    for z,x in obs:
        row=D.setdefault(keep(z),[0,0,0]); row[0]+=x[0];row[1]+=x[1];row[2]+=1
    v=[tuple(Q(D[keep(z)][a],D[keep(z)][2]) for a in range(2)) for z,_ in obs]
    return [[sum(x[i]*x[j] for x in v)/len(v) for j in range(2)] for i in range(2)]
A=cond(lambda z:z[0]); B=cond(lambda z:z[:2])
v=Q(9,2)
assert A==[[v,0],[0,v]] and B==[[v+4,0],[0,v]]
assert v*v<=B[0][0]*B[1][1]-B[0][1]*B[1][0]
# Two disjoint finite positive conditional interiors share an outside bit.
# If they are not conditionally independent the product substitution is false.
Z=0
for y in (-1,1):
    ex=ey=exy=0
    for i,j in product((-1,1),repeat=2):
        w=Q(2+y*i,4)*Q(3-y*j,6)
        ex+=w*i; ey+=w*j; exy+=w*i*j
    assert exy==ex*ey
    Z+=exy
assert Z==Q(-1,3)

rng=Random(153)
def centered(p,N):
    return tuple((x+N//2)%N-N//2 for x in p)
def sup(p):return max(map(abs,p))
def neg(p): return tuple(-x for x in p)
def add(p,q):return tuple(x+y for x,y in zip(p,q))
def path(p,q,N,lo,hi,b):
    a=centered(p,N); c=centered(q,N)
    assert all((x-y)%2==0 for x,y in zip(a,c))
    assert lo<=sup(a)<=hi and lo<=sup(c)<=hi
    bridge=tuple((lo//2)+((t-lo//2)%2) for t in a)
    def side(p):
        route=[p]
        pin=max(range(4),key=lambda k:abs(p[k]))
        other=(pin+1)%4
        for k in [other]+[j for j in range(4) if j!=other]:
            while route[-1][k]!=bridge[k]:
                a=list(route[-1]); gap=bridge[k]-a[k]
                a[k]+=(1 if gap>0 else -1)*min(abs(gap),b); route.append(tuple(a))
        return route
    P=side(a); T=side(c)
    assert P[-1]==T[-1]
    T=P+T[-2::-1]
    assert T[0]==a and T[-1]==c and all(lo//3<=sup(x)<=hi+1 for x in T)
    for x,y in zip(T,T[1:]):
        assert all((w-z)%2==0 for w,z in zip(x,y))
        assert max(abs(w-z) for w,z in zip(x,y))<=b
    assert len(T)<=9*(1+(2*hi+b-1)//b)
    return T
npaths=0
for N,r in [(1024,170),(1024,490),(2048,916)]:
    lo=r//2; hi=min(N//2,2*r); b=2*(r//60)
    while True:
        p=tuple(rng.randrange(-hi,hi+1) for _ in range(4))
        q=tuple(rng.randrange(-hi//2,hi//2)*2+z%2 for z in p)
        pp=centered(p,N);qq=centered(q,N)
        if not lo<=sup(pp)<=hi or not lo<=sup(qq)<=hi:continue
        outer=path(pp,qq,N,lo,hi,b); npaths+=1
        t=tuple(2*rng.randrange(-b//4,b//4+1) for _ in range(4))
        for mid in outer[::max(1,len(outer)//4)]:
            target=centered(neg(add(mid,t)),N)
            path(mid,target,N,lo//4,min(N//2,hi+b+1),b); npaths+=1
        if npaths>=150*(1+[(1024,170),(1024,490),(2048,916)].index((N,r))):break

# Exact counting before the sliding-box Fourier change of basis.
N=8; dim=2
G=list(product(range(N),repeat=dim)); D=list(product((-1,0,1),repeat=dim))
def op(x,y,s=1): return tuple((a+s*b)%N for a,b in zip(x,y))
def parity(x): return tuple(t%2 for t in x)
atoms={(2,2):3,(4,0):-3,(1,4):2,(3,0):-2}
def K(h):return atoms.get(h,0)
q={p:rng.randrange(-5,6) for p in product(range(2),repeat=dim)}
# Use a legitimate translation-invariant covariance: moving-average field
# of sparse independent noise plus a checkerboard-coset mixing field.
loc={(0,0):2,(1,0):1,(0,1):-2,(2,2):1}
def C(h):
    local=sum(a*loc.get(op(x,h),0) for x,a in loc.items())
    per=sum(a*q[tuple((x[i]+h[i])%2 for i in range(dim))] for x,a in q.items())
    return local+per
left=sum(K(h)*C(h) for h in G)
tot=0; nclasses=0
for x,y in product(D,repeat=2):
    d=op(y,x,-1)
    for z in product(range(2),repeat=dim):
        assert sum(K(op(h,d)) for h in G if parity(h)==z)==0
        nclasses+=1
    tot+=sum(K(op(h,d))*C(op(h,d)) for h in G)
assert left!=0 and tot==len(D)**2*left
print(f"{len(pins)} pins; exact nested and shared-exterior tests; {npaths} parity paths on fixed/near-wrap tori; {nclasses} shifted parity sums and exact sliding multiplicity")
