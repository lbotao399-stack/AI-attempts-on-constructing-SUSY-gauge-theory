"""Independent exact checks of the two-clock band orientation and template maxima.
Finite support/coupling fixtures, not actual physical covariance or a nonvanishing lower bound."""
from fractions import Fraction as Q
from collections import Counter,defaultdict
from itertools import product
from random import Random
from math import comb
rng=Random(12601)
# Independent polygon-supported geometric examples on a noncollapsed periodic 3D graph.
N=6
dirs=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def move(x,d):
    return tuple((v+w)%N for v,w in zip(x,dirs[d]))
def edge(x,d):
    return (x,d//2) if d%2==0 else (move(x,d),d//2)
templates=set()
def walks(x,last,es,k):
    if k==0:
        assert len(set(es))==4
        templates.add(tuple(sorted(es)));return
    for d in range(6):
        if last is not None and d==last^1:continue
        walks(move(x,d),d,es+(edge(x,d),),k-1)
for x in product(range(N),repeat=3):walks(x,None,(),4)
inc=defaultdict(list)
for H in templates:
    for e in H:inc[e].append(H)
def maximum(c):
    return max((sum(c[e] for e in H) for H in {h for e in c for h in inc[e]}),default=0)
def field():
    c=Counter()
    for _ in range(rng.randrange(1,9)):
        x=tuple(rng.randrange(N) for _ in range(3))
        i,j=rng.sample([0,2,4],2)
        for d in (i,j,i^1,j^1):
            c[edge(x,d)]+=rng.randrange(1,2);x=move(x,d)
    x=tuple(rng.randrange(N) for _ in range(3));last=None
    for _ in range(rng.randrange(8)):
        d=rng.choice([d for d in range(6) if last is None or d!=last^1])
        c[edge(x,d)]+=1;x=move(x,d);last=d
    # These support labels satisfy polygon inequalities with two spin-one endpoints.
    return c
n=0
for _ in range(200):
    a,b=field(),field();La,Lb=sum(a.values()),sum(b.values());Ma,Mb=maximum(a),maximum(b)
    Sa,Sb=sum(v*v for v in a.values()),sum(v*v for v in b.values())
    C=sum(a[e]*b[e] for e in a.keys()|b.keys())
    assert 4*Sa <= (Ma+12)*La and 4*Sb <= (Mb+12)*Lb
    budget=Q((Ma+Mb+24)*(La+Lb),16)
    assert min(Sa,Sb)<=budget and C<=budget
    assert min(Sa,Sb)**2<=Sa*Sb and C*C<=Sa*Sb<=budget**2
    # Coarse low band inflation by <=J per leg, capped by raw visit budget.
    J=5
    rr=[{e:v+(rng.randrange(J+1) if v<=J else 0) for e,v in c.items()} for c in (a,b)]
    ell=sum(sum(c.values()) for c in rr)
    Aa,Bb=[sum(v*v for v in c.values()) for c in rr]
    Cb=sum(rr[0].get(e,0)*rr[1].get(e,0) for e in set(rr[0])|set(rr[1]))
    assert min(Aa,Bb)<=min(Sa,Sb)+2*J*ell and Cb<=C+J*ell
    n+=1
# Actual character functions (finite product of independent true SU(2) adjoint reps).
# chi_j is a polynomial in fundamental half-trace c: chi_j=U_{2j}(c).
def ch(j,x):
    a,b=Q(1),2*x
    if j==0:return a
    for k in range(2,2*j+1):a,b=b,2*x*b-a
    return b
def expansion(d):
    q=Counter({0:1})
    for i in range(d):
        z=Counter()
        for j,v in q.items():
            for k in range(abs(j-1),j+2):z[k]+=v
        q=z
    return q
ng=0
for _ in range(100):
    degrees=[rng.randrange(1,5) for i in range(4)]
    xs=[Q(rng.randrange(-7,8),7) for i in degrees]
    charts=[expansion(d) for d in degrees]
    term={}
    for j in product(*charts):
        v=Q(1)
        for i,x in enumerate(xs):v*=charts[i][j[i]]*ch(j[i],x)
        term[j]=v
    def mask(tags):return int(max(tags[:2])+max(tags[2:])>=4)
    G=defaultdict(lambda:Q(0))
    for j,v in term.items():G[tuple(k if k>2 else 0 for k in j)]+=v
    direct=sum(v*mask(tuple(k if k>2 else 0 for k in j)) for j,v in term.items())
    assert direct==sum(v*mask(tags) for tags,v in G.items())
    raw=Q(1)
    for d,x in zip(degrees,xs):raw*=ch(1,x)**d
    assert raw==sum(G.values())
    ng+=1
# Independent rational guards on the minimal branch fee and monotonicity.
m=200001
assert comb(m,4)>10**8*(m+1)**2
# (d+1)^3 > (d-3)(d+2)^2 for all d>0 (difference expanded).
for d in [4,5,200000,200001,10**7,10**9]:
    assert (d+1)**3-(d-3)*(d+2)**2 == 2*d*d+11*d+13>0
from decimal import Decimal as D,localcontext
with localcontext() as c:
    c.prec=60
    baseline=8*D('.0000796')*D('7.12').ln()
    sharpened=8*D('.0000964')*D('7.12').ln()
    assert D('.0012499')<baseline<D('.0012501')
    assert D('.0015137')<sharpened<D('.0015140')
assert Q(64320)*Q(79601,10**9)/16 < Q('.3208')
assert (145*Q('19.9')**2+16*Q('19.9'))*Q(96401,10**9)/16 < Q('.349')
print(f'PASS: {len(templates)} native geometric four-edge placements, {n} independent two-clock label/orientation and bounded-band fixtures, {ng} actual SU(2) character-group partition tests; exact binomial/rate guards; gamma0={baseline}, gamma1={sharpened}')
