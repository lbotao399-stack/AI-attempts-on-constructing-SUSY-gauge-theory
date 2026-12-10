"""Exact R126 thinning, packing and multi-grade checks; not a thermal simulation."""
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product, combinations
from math import factorial
root=Path(__file__).resolve().parent.parent
def pin(name,sha):
    data=(root/name).read_bytes()
    assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==sha
pin('r125_research/mask125.md','5b0e94067ce5c1bd647d52a60b982f9344b58cbb')
pin('r125_research/fsum125.md','3574ea0e2fa377bf45cc2790413b03ce811d15f9')
pin('r125_research/strands125.md','34f68fa3a9b420319a654ae3f399dc33623df0fe')
pin('r118_research/twocut118.md','088349c41de0ce0723df2b5333bb0367c78a1885')
# Independent unrestricted endpoint count and renewal deconvolution, one orientation.
d=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
target=((1,0,0,0),(0,0,0,1))
cur={target[0]:1}; first=[0]; allhits=[1]
for k in range(1,29):
    nx=defaultdict(int)
    for (x,y,z,i),m in cur.items():
        for j,(a,b,c) in enumerate(d):
            if (i^1)!=j: nx[x+a,y+b,z+c,j]+=m
    cur=nx; allhits.append(sum(cur.get(t,0) for t in target))
    first.append(allhits[k]-sum(first[i]*allhits[k-i] for i in range(1,k)))
assert first[4:9]==[4,16,44,256,748] and first[28]==12713396484360016
# Reverse all directions to compute all free 16-step suffixes reaching either target.
cur={t:1 for t in target}
for k in range(16):
    nx=defaultdict(int)
    for (x,y,z,j),m in cur.items():
        a,b,c=d[j]
        for i in range(6):
            if (i^1)!=j: nx[x-a,y-b,z-c,i]+=m
    cur=nx
assert max(cur.values())==141948996
tab=[('1',340,48),('1.05',263,64),('1.10',204,80),('1.20',123,120),('1.30',72,210),('1.35',52,320)]
for vs,u,D in tab:
    v=F(vs); q=F('.13668')*v*F('1.001')*F('1.00002')
    tq=5*q
    r=sum(h*q**k for k,h in enumerate(first))+F(max(cur.values()),5**16)*tq**29/(1-tq)
    K=r+tq**(D+1)/(1-tq)
    assert u*K < F('.9997') and 1+6*q/(1-tq)<20
    assert 2*(20+20**2*u/(1-u*K))<10**10
    assert u*v*F('1.001')<341
q=F(1000,1001); j=200000; H=10**10*(1+400000)**3
assert q*((2*j+3)*F(1,2*j+1))**2 < F(1999,2000)
assert 2*q**1000<1 and 16*1000*H*2000*(2*j+1)**2<2**199
def eupper(x,n):
    return sum(x**i/factorial(i) for i in range(n+1))+x**(n+1)/factorial(n+1)/(1-x/(n+2))
assert eupper(F(1,4)/F('.0429'),70)<340
assert eupper(F(1,4)/F('.3153'),36)<F('2.21')
# AP transport on 4^3 with noncommuting signed color permutations. Walk tree up to 6,
# exact ordinary products, one pruned subset, and multiplicities of each reduced core.
N=4; I=(1,2,3)
rot=[(1,-3,2),(3,2,-1),(-2,1,3)]
def mul(a,b):return tuple((1 if x>0 else -1)*b[abs(x)-1] for x in a)
def inv(a):return tuple(next(i*(1 if a[i-1]>0 else -1) for i in (1,2,3) if abs(a[i-1])==k) for k in (1,2,3))
def link(x,j):
    i=j//2; sign=1 if j%2==0 else -1
    y=tuple((a+(sign if i==k else 0))%N for k,a in enumerate(x))
    p=x if sign==1 else y
    eid=3*((p[0]*N+p[1])*N+p[2])+i+1
    A=rot[(eid+i)%3]; A=A if p[i]!=N-1 else tuple(-a for a in A)
    return sign*eid,y,A if sign==1 else inv(A),eid%7 not in (2,5)
assert mul(rot[0],rot[1])!=mul(rot[1],rot[0])
full=[Counter() for _ in range(7)]; pruned=[Counter() for _ in range(7)]; transport={():I}
def walks(x,k,p,A,live):
    full[k][p]+=1
    if live:pruned[k][p]+=1
    assert transport[p]==A
    if k==6:return
    for j in range(6):
        e,y,U,retain=link(x,j); B=mul(A,U)
        if p and p[-1]==-e:t=p[:-1]
        else:
            t=p+(e,)
            if t not in transport:transport[t]=mul(transport[p],U)
        walks(y,k+1,t,B,live and retain)
walks((3,3,3),0,(),I,True)
for k in range(7):
    assert sum(full[k].values())==6**k
    assert all(pruned[k][p]<=v for p,v in full[k].items())
    bylen=defaultdict(set)
    for core,count in full[k].items():bylen[len(core)].add(count)
    assert all(len(z)==1 for z in bylen.values())
assert full[4][()]>pruned[4][()]>0
# Exact exclusive-grade combination over two clock-specific finite packing graphs.
# Scale-free fixture uses integer linear score rather than a floating stand-in for logs.
xs=((0,0),(1,0),(4,0),(0,1),(3,1));D=3
def packed(g):
    return max(sum(g[i] for i in I) for k in range(6) for I in combinations(range(5),k)
               if all(xs[i][1]!=xs[j][1] or abs(xs[i][0]-xs[j][0])>=D for i,j in combinations(I,2)))
def f(g):return int((sum(g)+4*packed(g)>=13 or 2*sum(g)>=15) and max(g[:3])>=2 and max(g[3:])>=2)
def subset(g,m):return tuple(x if m>>i&1 else 0 for i,x in enumerate(g))
def coeff(g):
    M=sum(1<<i for i,x in enumerate(g) if x)
    return sum((-1 if (m^M).bit_count()%2 else 1)*f(subset(g,m)) for m in range(32) if not(m&~M))
from functools import lru_cache
f=lru_cache(None)(f);coeff=lru_cache(None)(coeff)
for g in product(range(4),repeat=5):
    M=sum(1<<i for i,x in enumerate(g) if x)
    assert sum(coeff(subset(g,m)) for m in range(32) if not(m&~M))==f(g)
    if coeff(g):assert f(g)
print('PASS 6 exact packed first-return+suffix+remote-hit bounds; fixed-floor tail; 55,987 true AP/noncommuting ordinary paths and thinned core classes; 1024 packing/conjunction grade identities.')
