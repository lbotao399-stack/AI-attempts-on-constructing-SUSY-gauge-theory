"""Exact finite gauge-label pairing, decomposed strand/witness guards.
The graph fixture verifies combinatorial support, not an analytic Green coefficient's value."""
from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as F
import random
rng=random.Random(125)

def pair_counts(groups):
    n=sum(len(x) for x in groups.values())
    assert n%2==0 and max(map(len,groups.values()),default=0)<=n//2
    match={}
    while n:
        keys=sorted((k for k in groups if groups[k]),key=lambda k:len(groups[k]),reverse=True)
        a,b=keys[:2];x=groups[a].pop();y=groups[b].pop();match[x]=y;match[y]=x;n-=2
        assert max(map(len,groups.values()),default=0)<=n//2
    return match
# All finite six-incidence counts of small size (terminals tested in graph).
np=0
for v in product(range(5),repeat=6):
    if sum(v)%2 or max(v)>sum(v)//2:continue
    gp={i:[(i,j) for j in range(n)] for i,n in enumerate(v)}
    p=pair_counts(gp)
    assert len(p)==sum(v) and all(p[p[x]]==x and x[0]!=p[x][0] for x in p)
    np+=1

N=6
def move(x,a,d=1):return tuple((v+d*(i==a))%N for i,v in enumerate(x))
def edge(x,y):return tuple(sorted((x,y)))
dirs=[(a,d) for a in range(3) for d in (-1,1)]
def randsite():return tuple(rng.randrange(N) for _ in range(3))
def fixture():
    j=Counter();x=randsite();v=x;prev=None
    for _ in range(rng.randrange(14)):
        a,d=rng.choice([z for z in dirs if prev is None or z!=(prev[0],-prev[1])]);w=move(v,a,d)
        j[edge(v,w)]+=1;v=w;prev=(a,d)
    y=v
    for _ in range(rng.randrange(1,30)):
        v=randsite();a,b=rng.sample(range(3),2);d,e=rng.choice([-1,1]),rng.choice([-1,1])
        ws=[v,move(v,a,d),move(move(v,a,d),b,e),move(v,b,e),v];k=rng.randrange(1,9)
        for a,b in zip(ws,ws[1:]):j[edge(a,b)]+=k
    return j,x,y

def strands(j,x,y):
    at=defaultdict(lambda:defaultdict(list));opp={};term=[]
    for e,k in j.items():
        u,v=e
        for i in range(2*k):
            a=(u,e,i);b=(v,e,i);at[u][e].append(a);at[v][e].append(b);opp[a]=b;opp[b]=a
    for v,i in [(x,0),(y,1)]:
        g=('term',i)
        for t in range(2):
            a=(v,g,t);at[v][g].append(a);term.append(a)
    p={}
    for v,groups in at.items():
        for z in groups.values():rng.shuffle(z)
        p.update(pair_counts(groups))
    seen=set();paths=[];cycles=[]
    def advance(cur):
        e=cur[1];other=opp[cur];seen.update([cur,other])
        return e,p[other]
    for h in term:
        if h in seen:continue
        seen.add(h);cur=p[h];w=[]
        while cur in opp:
            assert cur not in seen
            e,cur=advance(cur);w.append(e)
        assert cur in term;seen.add(cur);paths.append(w)
    for h in opp:
        if h in seen:continue
        cur=h;w=[]
        while True:
            assert cur not in seen
            e,cur=advance(cur);w.append(e)
            if cur==h:break
        cycles.append(w)
    assert len(paths)==2 and all(len(c)>=4 for c in cycles)
    assert Counter(e for w in paths+cycles for e in w)==Counter({e:2*k for e,k in j.items()})
    for pth in paths:
        assert all(a!=b for a,b in zip(pth,pth[1:]))
    for cyc in cycles:
        assert all(cyc[i]!=cyc[(i+1)%len(cyc)] for i in range(len(cyc)))
    return paths,cycles
nwalk=ncapture=0
for _ in range(200):
    a,x,y=fixture();b,u,v=fixture()
    p,c=strands(a,x,y);q,d=strands(b,u,v);D=a+b;L=sum(D.values())
    m=[];mn=[];ms=[];full=0
    for cyc in c+d:
        for i in range(len(cyc)):
            H=[cyc[(i+j)%len(cyc)] for j in range(4)]
            assert len(set(H))==4
            m.append(sum(D[e] for e in H));full+=1
        assert sum(sum(D[cyc[(i+j)%len(cyc)]] for j in range(4)) for i in range(len(cyc)))==4*sum(D[e] for e in cyc)
        nwalk+=1
    for pth in p+q:
        for i in range(0,len(pth)-3,4):
            H=pth[i:i+4];assert len(set(H))==4;m.append(sum(D[e] for e in H))
        nwalk+=1
    M=max(m,default=0)
    sq=sum(z*z for z in D.values());Q1=sum(j*D[e] for e,j in a.items());Q2=sum(j*D[e] for e,j in b.items())
    assert Q1+Q2==sq
    assert sq<=F(L*M,4)+6*max(D.values(),default=0)
    assert min(Q1,Q2)<=F(L*M,8)+3*L
    ncapture+=1

# Four-step geometry independently enumerate all NB directions in the ordinary cover,
# verifying that two consecutive square windows cannot turn into a different square.
ng=0
from collections import Counter
step=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
for ds in product(range(6),repeat=5):
    if any(a^1==b for a,b in zip(ds,ds[1:])):continue
    vs=[(0,0,0)]
    for i in ds:vs.append(tuple(a+b for a,b in zip(vs[-1],step[i])))
    edges=[edge(a,b) for a,b in zip(vs,vs[1:])]
    assert len(set(edges[:4]))==len(set(edges[1:]))==4
    if vs[0]==vs[4] and vs[1]==vs[5]:assert ds[0]==ds[4] and set(edges[:4])==set(edges[1:])
    ng+=1

def log_low(x,n=70):
    k=0
    while x>=2:x/=2;k+=1
    def z(y):
        a=(y-1)/(y+1);return 2*sum(a**(2*m+1)/F(2*m+1) for m in range(n))
    return z(x)+k*z(F(2))
assert F(164,1000)*log_low(F(10))>F(3,8)
assert F(192,1000)*log_low(F(712,100))>F(3,8)
assert F(1921,10000)/8==F(240125,10000000)
assert F(1641,10000)/8==F(205125,10000000)
print(f"PASS: {np} even six-group pairings, {nwalk} extracted true-spin graph walks, {ncapture} paired-clock captures, {ng} exact 5-step NB geometry; log/cap checks")
