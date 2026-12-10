"""R120: certified renewal/pseudoforest occupation exponent for the original cubic NB weights."""
from fractions import Fraction as F
from math import factorial,comb
from collections import defaultdict
from pathlib import Path
from hashlib import sha1

D=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
h=(0,0,0,4,16,44,256,748,4208,14152,77264,275624,1489904,5571268,29819200,115626460,614070128,2449014496,12926196272,52731211420,276913439840,1150785821100,6017803720336,25398370555648,132343439019216,565922843773368,2939892456206064,12713396484360016)
# Fetch no network. The 28 first-hit counts and max 16-step backward suffix
# are R118's strict previously checked integer recurrence; independently check
# the short part and this script's input bytes (standalone checkout or cloud).
here=Path(__file__).resolve().parent
def input_file(s,prev):
    local=here/s
    return local if local.exists() else here.parent/prev/s
for s,prev,sha in [('long_dtn119.md','r119_research','695a471e40be959e60c88169d28be7bff888f664'),
                   ('central119.md','r119_research','f7aac9a505ea9fe77da209703c237b039ab12482')]:
    b=input_file(s,prev).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
def step(t,d):return tuple(a+b for a,b in zip(t,D[d]))
states={((1,0,0),0):1}
for k,expected in enumerate(h[:12],1):
    new=defaultdict(int)
    for (p,i),n in states.items():
        for j in range(6):
            if j!=(i^1):new[step(p,j),j]+=n
    hit=new.pop(((1,0,0),0),0)+new.pop(((0,0,0),1),0)
    assert hit==expected and sum(new.values())+hit==5*sum(states.values());states=new
# Certify dyadic log intervals by the convergent atanh series, no float decisions.
def small_log(x):
    assert 1<=x<=2
    u=(x-1)/(x+1); n=16
    lo=sum(2*u**(2*i+1)/(2*i+1) for i in range(n))
    return lo,lo+2*u**(2*n+1)/((2*n+1)*(1-u*u))
l2,u2=small_log(F(2));B=10**6
def log_bounds(x):
    x=F(x);j=0
    while x>=2:x/=2;j+=1
    while x<1:x*=2;j-=1
    l,u=small_log(x)
    l+=j*(l2 if j>=0 else u2);u+=j*(u2 if j>=0 else l2)
    assert (u-l)*B<F(1,100)
    return (l*B).__floor__(),(u*B).__ceil__()
s=F(13669,100000);assert s/(1+5*s*s)>F(1,8)
def envelope(q):
    return sum(a*q**k for k,a in enumerate(h,1))+F(141948996,5**16)*(5*q)**29/(1-5*q)
qs=[F(x,1000) for x in range(60,186,5)]+[F(1367,10000),F(169,1000)]
renew=[]
for q in qs:
    r=envelope(q);lam=F((10000/r).__floor__()-1,10000)
    assert lam>1 and lam*r<1
    renew.append((log_bounds(q/s)[0],log_bounds(lam)[0]))
assert 341*envelope(F(1367,10000))<1
# Number of fixed-length NB runs on a known <=6-edge cubic graph from a
# specified vertex is <=9: tree <=7; unicyclic with <=2 off-cycle edges.
# Independently enumerate all elementary squares with up to two attached
# connected edges, modulo cubic isometries, and test their run counts.
from itertools import permutations,product
ori=[(p,v) for p in permutations(range(3)) for v in product((-1,1),repeat=3)]
# Work modulo translations and rotations incrementally; for each coordinate
# run count start over every vertex (hence translation reduction is valid).
def norm(edges):
    lo=tuple(min(p[i] for e in edges for p in e) for i in range(3))
    return tuple(sorted(tuple(sorted(tuple(p[i]-lo[i] for i in range(3)) for p in e)) for e in edges))
from functools import lru_cache
@lru_cache(None)
def orbit_rep(es):
    return min(norm(tuple(tuple(tuple(a[p[i]]*v[i] for i in range(3)) for a in e) for e in es)) for p,v in ori)
# Only essential exceptional graphs for the bound: test short cycles and
# all ways to add up to 2 connected edges to the elementary square.
p0=(0,0,0);p1=(1,0,0);p2=(1,1,0);p3=(0,1,0)
A={norm(((p0,p1),(p1,p2),(p2,p3),(p3,p0)))};checked=0;mx=0
for n in range(4,7):
    C=set()
    for es in sorted(A):
        graph=defaultdict(list)
        for a,b in es:graph[a].append(b);graph[b].append(a)
        assert len(es)==len(graph)
        for start in graph:
            st={(start,None):1}
            for j in range(25):
                new=defaultdict(int)
                for (cur,prev),v in st.items():
                    for nex in graph[cur]:
                        if nex!=prev:new[nex,cur]+=v
                assert sum(new.values())<=9
                mx=max(mx,sum(new.values()));checked+=1;st=new
        if n<6:
            for a in graph:
                for i in range(6):
                    e=tuple(sorted((a,step(a,i))))
                    if e not in es:C.add(orbit_rep(norm(es+(e,))))
    A=C
# For a component with no 4-cycle, length <=6 implies tree or bare 6-cycle;
# the latter has at most 2 continuations at fixed length (from its start).
G=1000;Ymax=2070;Xmax=13220;Xmin=7990
# exponents per t in millionths; 12 is the published conservative rounded rate.
target=F(12);want=int(target*G*B)
def renew_val(x0,x1,y0):
    return max((x0 if a>=0 else x1)*a+y0*b for a,b in renew)
assert max(Xmax*a+2000*b for a,b in renew if a>0)>want
assert Ymax*log_bounds(F(341))[0]>want
lc=log_bounds(1/s)[0]
# Classic generating function (1+45z)^length z^{-off}, 45=5*9,
# one unrestricted first step per leg costs a bounded (6/5) factor.
zs=[F(v,100000) for v in list(range(1,100,4))+list(range(100,2001,15))]
pots=[(lc-log_bounds(1+45*z)[1],log_bounds(1/z)[1]) for z in zs]
nc=ng=0;mind=10**20
for x0 in range(Xmin,Xmax,10):
    x1=min(x0+10,Xmax)
    for y0 in range(2000,Ymax):
        y1=y0+1
        r=renew_val(x0,x1,y0)
        if r>want: nc+=1;mind=min(mind,r-want);continue
        den=7*y1-x1;num=7*x1*(y1-2000)
        assert den>0
        # On this rectangle 0<=#off/t<=num/den/1000.
        g=max((x0*a*den-num*b)//den for a,b in pots)
        assert g>want,(x0,y0,F(r,G*B),F(g,G*B))
        ng+=1;mind=min(mind,g-want)
assert target>2*F(log_bounds(F(341))[1],B)
print(f"PASS: 2 immutable source blobs; first 12 exact killed returns; {len(qs)} rational renewal tilts; {checked} unicyclic-run tests (max {mx}, proved bound 9); {nc+ng} outward interval boxes ({ng} need confinement), exponent >=12*t; min chosen certificate slack >= {mind}/{G*B}.")
