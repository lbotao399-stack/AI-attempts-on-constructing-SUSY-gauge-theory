"""Exact finite square-root congruence, unit pair and support/mark controls."""
from fractions import Fraction as F
from math import comb
from itertools import combinations
from random import Random
rng=Random(208143)
def I(n):return [[F(i==j)for j in range(n)]for i in range(n)]
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)]for r in a]
def ad(a,b):return [[x+y for x,y in zip(r,s)]for r,s in zip(a,b)]
def sc(a,c):return [[x*c for x in r]for r in a]
def diag(a,b):
    n=len(a);m=len(b)
    return [r+[F(0)]*m for r in a]+[[F(0)]*n+r for r in b]
def rc():return F(rng.randint(-4,4),7)
def pf(a):
    if not a:return F(1)
    if len(a)%2:return F(0)
    return sum((-1)**(j-1)*a[0][j]*pf([[a[i][k]for k in range(1,len(a))if k!=j]for i in range(1,len(a))if i!=j])for j in range(1,len(a)))
cs=[F(comb(2*k,k),4**k)for k in range(121)]
for k,c in enumerate(cs):
    assert 0<c<=1 and sum(cs[j]*cs[k-j]for j in range(k+1))==1
# Original literal spin C and signed permutation into canonical pairs.
C=[[F(0),F(0),F(0),F(1)],[F(0),F(0),F(-1),F(0)],
   [F(0),F(1),F(0),F(0)],[F(-1),F(0),F(0),F(0)]]
J=sc(C,-1)
Jpair=[[F(0),F(1),F(0),F(0)],[F(-1),F(0),F(0),F(0)],
       [F(0),F(0),F(0),F(1)],[F(0),F(0),F(-1),F(0)]]
P=[[F(-1),F(0),F(0),F(0)],[F(0),F(0),F(1),F(0)],
   [F(0),F(0),F(0),F(1)],[F(0),F(1),F(0),F(0)]]
assert mm(mm(P,Jpair),tr(P))==J
roots=0
for _ in range(150):
    n=4;N=[[rc()if i<j else F(0)for j in range(n)]for i in range(n)]
    T=diag(N,tr(N));J0=[[F(0)]*n+r for r in I(n)]+[[-v for v in r]+[F(0)]*n for r in I(n)]
    assert mm(T,J0)==mm(J0,tr(T))
    b=I(2*n);g=I(2*n);pow0=I(2*n)
    for k in range(1,n):
        pow0=mm(pow0,T);b=ad(b,sc(pow0,cs[k]));g=ad(g,pow0)
    assert mm(b,b)==g and mm(mm(b,J0),tr(b))==mm(g,J0)
    # relative inverse sqrt of I+X with X=-T, pulled unit precision J0^-1+D.
    X=sc(T,-1);D=mm(sc(J0,-1),X);assert D==sc(tr(D),-1)
    assert mm(ad(sc(J0,-1),D),mm(mm(b,J0),tr(b)))==I(2*n)
    roots+=1
def add(a,b):
    c=a.copy()
    for k,v in b.items():c[k]=c.get(k,F(0))+v
    return {k:v for k,v in c.items()if v}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            par=sum((j&((1<<k)-1)).bit_count()for k in range(i.bit_length())if i>>k&1)
            c[i|j]=c.get(i|j,F(0))+(-1)**par*x*y
    return {k:v for k,v in c.items()if v}
one={0:F(1)}
def gen(i):return {1<<i:F(1)}
def s(a,c):return {k:v*c for k,v in a.items()if v*c}
def prod(xs):
    z=one
    for x in xs:z=mul(z,x)
    return z
def wick(a,G,nph):
    out={}
    for k,v in a.items():
        ls=[i for i in range(len(G))if k>>(nph+i)&1]
        ext=k&((1<<nph)-1)
        z=pf([[G[i][j]for j in ls]for i in ls])
        out[ext]=out.get(ext,F(0))+v*z
    return {k:v for k,v in out.items()if v}
def subst(a,rows,nph):
    out={}
    for k,v in a.items():
        z={0:v}
        for i in range(k.bit_length()):
            if k>>i&1:z=mul(z,gen(i)if i<nph else rows[i-nph])
        out=add(out,z)
    return out
redundant=balanced=group=0
for _ in range(150):
    n=4;ph=4
    G=[[F(0)for j in range(n)]for i in range(n)]
    for i,j in combinations(range(n),2):G[i][j]=rc();G[j][i]=-G[i][j]
    K=[[F(0)]*(2*n)for i in range(2*n)]
    for i in range(n):K[i][n+i]=F(1);K[n+i][i]=F(-1)
    rows=[]
    for i in range(n):
        r=gen(ph+i)
        for j in range(n):r=add(r,s(gen(ph+n+j),-G[i][j]/2))
        rows.append(r)
    # original full finite even source/field polynomial incl nonlinear shapes
    X=one.copy()
    for k in range(1,1<<(ph+n)):
        if k.bit_count()%2==0 and rng.randrange(7)==0:X[k]=rc()
    Z=subst(X,rows,ph)
    assert wick(Z,K,ph)==wick(X,G,ph)
    assert sum(abs(v)for v in wick(Z,K,ph).values())<=sum(abs(v)for v in Z.values())
    redundant+=1
    # independent signed local bare map, actual C spin pairs
    Xp=subst(X,[s(gen(ph+1),-1),gen(ph+2),gen(ph+3),gen(ph+0)],ph)
    # use the literal map from P, not the above unsorted demonstration:
    r=[s(gen(ph),-1),gen(ph+2),gen(ph+3),gen(ph+1)]
    assert wick(subst(X,r,ph),Jpair,ph)==wick(X,J,ph)
    balanced+=1
    # two disjoint unit-site components, full joint contraction exact
    u=add(one,s(mul(gen(ph),gen(ph+1)),rc()))
    v=add(one,s(mul(gen(ph+2),gen(ph+3)),rc()))
    assert wick(mul(u,v),Jpair,ph)==mul(wick(u,Jpair,ph),wick(v,Jpair,ph))
    flag=rng.choice((0,1));assert wick(s(mul(u,v),flag),Jpair,ph)==s(mul(wick(u,Jpair,ph),wick(v,Jpair,ph)),flag)
    group+=1
# Shared site unit contraction cannot be performed separately.
assert wick(mul(gen(4),gen(5)),Jpair,4)==one
assert not wick(gen(4),Jpair,4) and not wick(gen(5),Jpair,4)
fees=0
for _ in range(700):
    a=abs(rc());h=a+abs(rc())+1;b=abs(rc());c=abs(rc());d=rng.randrange(8)
    assert c*a**d*b<=c*h**(d+1)*b/h
    gX=abs(rc());gF=gX*F(rng.randrange(11),10)
    assert gX+b/h*gF<=gX*(1+b/h)
    fees+=1
print("binomial convolution",len(cs),"exact square/relative covariance",roots)
print("redundant unit full polynomial",redundant,"literal spin unit",balanced,"component/flag",group,"root fee",fees,"shared contraction negative 1")
