"""Independent exact audit: free NB kernel/renewal inversion, abstract graphs, adaptive interval cover."""
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from hashlib import sha1

here=Path(__file__).resolve().parent
def pin(prev,name,blob):
    p=here/name
    if not p.is_file(): p=here.parent/prev/name
    b=p.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==blob
pin('r118_research','literal_tail118.md','1d9ccb18d5b4af6cdc54680daa4935c7cf584c08')
pin('r118_research','twocut118.md','088349c41de0ce0723df2b5333bb0367c78a1885')
pin('r119_research','long_dtn119.md','695a471e40be959e60c88169d28be7bff888f664')

# Cube cover encoded in radix 128; all queried offsets are strictly inside +/- 32.
dirs=(1,-1,128,-128,128**2,-128**2)
vec={1:[1,0,0,0,0,0],0:[0,1,0,0,0,0]}
U=[1]; hits=[0]
for k in range(1,29):
    incoming=defaultdict(lambda:[0]*6)
    for pos,v in vec.items():
        for j,h in enumerate(v):
            if h: incoming[pos-dirs[j]][j]+=h
    vec={p:[sum(v)-v[i^1] for i in range(6)] for p,v in incoming.items()}
    assert sum(map(sum,vec.values()))==2*5**k
    if k==16:
        suffix=max(max(v) for v in vec.values())
        assert suffix==141948996
    U.append(vec.get(1,[0]*6)[0])
    assert U[-1]==vec.get(0,[0]*6)[1]
    f=U[-1]-sum(hits[i]*U[k-i] for i in range(1,k))
    assert f>=0
    hits.append(f)
assert hits[1:9]==[0,0,0,4,16,44,256,748]
assert hits[-1]==12713396484360016
# Distinct plaquettes on actual spatial cover cannot share a two-edge path;
# test every shifted square intersecting a fixed square (relative shifts <=2).
bvec=[(1,0,0),(0,1,0),(0,0,1)]
def add(p,q):return tuple(x+y for x,y in zip(p,q))
def sq(p,i,j):
    a=add(p,bvec[i]);b=add(p,bvec[j]);c=add(a,bvec[j])
    return frozenset(tuple(sorted(e)) for e in ((p,a),(p,b),(a,c),(b,c)))
ori=list(combinations(range(3),2));S=sq((0,0,0),0,1)
for i,j in ori:
    for x in range(-2,3):
        for y in range(-2,3):
            for z in range(-2,3):
                T=sq((x,y,z),i,j)
                assert S==T or len(S&T)<=1

# Enumerate abstract trees by appending leaves in all orders and square-based
# unicyclic graphs by the same rule up to six edges. This is a superset of
# realizable lattice subgraphs. All fixed lengths <=22; all-length statement
# uses the unique tree path/entry/exit argument, not finite testing.
checks=0; gtested=0; maxruns=0
def auditgraph(edges,n):
    global checks,gtested,maxruns
    adj=[[] for _ in range(n)]
    for a,b in edges: adj[a].append(b);adj[b].append(a)
    gtested+=1
    for start in range(n):
        st={(-1,start):1}
        for k in range(23):
            cnt=sum(st.values())
            assert cnt<=9
            maxruns=max(maxruns,cnt);checks+=1
            if not st: break
            new=defaultdict(int)
            for (i,j),v in st.items():
                for dst in adj[j]:
                    if dst!=i: new[j,dst]+=v
            st=new
    if len(edges)<6:
        for p in range(n):auditgraph(edges+[(p,n)],n+1)
auditgraph([],1)
auditgraph([(0,1),(1,2),(2,3),(3,0)],4)
auditgraph([(i,(i+1)%6) for i in range(6)],6)

# Independent log enclosure: after dyadic scaling use log r = sum (1-1/r)^k/k.
# With 1<=r<=2, omitted tail <= 2^-64; each rational arithmetic step
# is rounded down or up on a fixed high precision integer grid.
P=10**20;B=10**8
def up(a,b): return -((-a)//b)
def series(r):
    w=1-1/r; a,b=w.numerator,w.denominator
    assert 0<=2*a<=b
    lo=hi=P; acc=tip=0
    for i in range(1,65):
        lo=(lo*a)//b;hi=up(hi*a,b)
        acc+=lo//i;tip+=up(hi,i)
    return acc,tip+up(P,2**64)
L2,H2=series(F(2))
@lru_cache(None)
def log(q):
    q=F(q);n=0
    while q>=2:q/=2;n+=1
    while q<1:q*=2;n-=1
    lo,hi=series(q)
    lo+=n*(L2 if n>=0 else H2);hi+=n*(H2 if n>=0 else L2)
    return lo*B//P,up(hi*B,P)
s=F(13669,100000); assert s/(1+5*s*s)>F(1,8) and 5*s*s<1
def R(q):
    return sum(h*q**i for i,h in enumerate(hits)) + F(suffix,5**16)*(5*q)**29/(1-5*q)
qs=[F(i,1000) for i in range(60,186,5)]+[F(1367,10000),F(169,1000)]
renew=[]
for q in qs:
    env=R(q)
    lam=F((10**6/env).__floor__()-1,10**6)
    assert 1<=lam and env*lam<1
    renew.append((log(q/s)[0],log(lam)[0]))
zs={F(i,100000) for i in [*range(1,100,4),*range(100,2001,15)]}
confin=[(log(1/(s*(1+45*z)))[0],log(1/z)[1]) for z in zs if s*(1+45*z)<1]
g=10**6;target=12*g*B
assert max(13220000*a+2*g*b for a,b in renew if a>0)>target
assert 341*R(F(1367,10000))<1 and 2070000*log(F(341))[0]>target
assert 2*log(F(341))[1]<12*B
count=[0,0];deep=0;slack=None
def visit(x,X,y,Y,depth):
    global deep,slack
    r=max((x if a>=0 else X)*a+y*b for a,b in renew)
    den=7*Y-X;num=7*X*(Y-2*g)
    assert den>0 and 0<=num
    cc=max(x*a-num*b//den-(num*b%den!=0) for a,b in confin)
    if max(r,cc)>target:
        k=int(cc>r)
        count[k]+=1
        gap=max(r,cc)-target
        slack=gap if slack is None else min(slack,gap)
        deep=max(deep,depth)
        return
    # A new dyadic cover, not a replay of the author's fixed-width rectangles.
    assert depth<20 and X-x>1 and Y-y>1,(x,X,y,Y)
    m=(x+X)//2;n=(y+Y)//2
    for i,j in ((x,m),(m,X)):
        for k,h in ((y,n),(n,Y)):
            visit(i,j,k,h,depth+1)
visit(7990000,13220000,2*g,2070000,0)
print('PASS independent: all 28 via free-renewal inversion, suffix max',suffix,
      '; abstract graphs/checks/run-max',gtested,checks,maxruns,
      '; adaptive boxes (renewal,confinement)',count,'max depth',deep,
      'smallest accepted slack',F(slack,g*B))
