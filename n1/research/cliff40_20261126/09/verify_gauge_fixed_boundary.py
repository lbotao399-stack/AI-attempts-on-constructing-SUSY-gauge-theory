from itertools import product
from fractions import Fraction as F
from random import Random

# Exact quaternion subgroup Q8; verifies the change of coordinates and
# measure factorization for a noncommutative finite analogue, not SU2 Haar.
G=tuple((sgn,k) for sgn in (1,-1) for k in range(4))
I=(1,0)
def mul(a,b):
    s,i=a; t,j=b
    if i==0: return s*t,j
    if j==0: return s*t,i
    if i==j: return -s*t,0
    k=6-i-j
    return s*t*(1 if (i,j) in ((1,2),(2,3),(3,1)) else -1),k
def inv(a): return a if a[1]==0 else (-a[0],a[1])
seen=set()
edges=((1,0),(1,2),(3,4),(2,3),(4,0))
for u in product(G,repeat=5):
    h=(I,inv(u[0]),mul(inv(u[0]),u[1]),I,u[2])
    z=tuple(mul(mul(h[a],g),inv(h[b])) for (a,b),g in zip(edges,u))
    assert z[:3]==(I,I,I)
    assert tuple(mul(mul(inv(h[a]),g),h[b]) for (a,b),g in zip(edges,z))==u
    code=(h[1],h[2],h[4],z[3],z[4])
    assert code not in seen
    seen.add(code)
assert len(seen)==8**5

# Exact first-exit injection and weighted surface control on periodic lattices.
def check_area(periods,A):
    points=list(product(*(range(n) for n in periods)))
    n=len(periods)
    steps=tuple(product((-1,0,1),repeat=n))
    def add(a,b): return tuple((x+y)%p for x,y,p in zip(a,b,periods))
    bd={a for a in A if any(add(a,s) not in A for s in steps)}
    reps=tuple(product(*(range(-(p//2),p-p//2) for p in periods)))
    B=F(0); cross=F(0); r=F(2,3)
    for z in reps:
        d=max(map(abs,z))
        if d==0: continue
        path=[tuple((1 if x>0 else -1)*min(abs(x),j) for x in z) for j in range(d+1)]
        codes=set()
        count=0
        for a in A:
            if add(a,z) in A: continue
            count+=1
            k=next(j for j in range(1,d+1) if add(a,path[j]) not in A)
            b=add(a,path[k-1])
            assert b in bd and (k,b) not in codes
            codes.add((k,b))
        assert count<=d*len(bd)
        weight=r**(2*max(0,d-2))
        B+=d*weight; cross+=count*weight
    assert cross<=len(bd)*B
rng=Random(632)
pts=list(product(range(3),repeat=2))
surfaces=0
for bits in range(1,2**len(pts)-1):
    A={a for k,a in enumerate(pts) if bits&(1<<k)}
    check_area((3,3),A); surfaces+=1
for periods in ((3,3,3,3),(4,3,3,3),(7,4,3,3)):
    pts=list(product(*(range(n) for n in periods)))
    for n in range(4):
        A={p for p in pts if rng.randrange(4)<=n}
        check_area(periods,A); surfaces+=1

# Positive exact conditional ratio controls and double telescope.
ratios=0
for n,m in product(range(1,8),repeat=2):
    f=[[F(rng.randrange(-30,31),rng.randrange(1,9)) for j in range(m+1)] for i in range(n+1)]
    assert sum(f[i+1][j+1]-f[i][j+1]-f[i+1][j]+f[i][j] for i in range(n) for j in range(m))==f[n][m]-f[0][m]-f[n][0]+f[0][0]
    u=[F(rng.randrange(1,31),rng.randrange(1,9)) for i in range(n)]
    v=[F(rng.randrange(1,31),rng.randrange(1,9)) for i in range(n)]
    raw=[a/b for a,b in zip(u,v)]
    p=[a/sum(u) for a in u]; q=[b/sum(v) for b in v]
    for a,b in zip(p,q): assert min(raw)/max(raw)<=a/b<=max(raw)/min(raw)
    ratios+=n
print(f'PASS exact forest quotient {len(seen)}, periodic surface {surfaces}, rectangle 49, normalized ratio {ratios}')

# Periodic shifted cuts, including a last short tile and no cut if n≤ell.
# Exact per-axis probability, then the four-axis union is an ordinary union bound.
cut_tests=0
for ell in range(3,15):
    for R in range(1,(ell-1)//2+1):
        for n in range(1,3*ell+3):
            cuts=list(range(0,n,ell)) if n>ell else []
            prob=F(sum(any((c+s)%n in {j%n for j in range(-R+1,R+1)} for c in cuts) for s in range(n)), n)
            assert prob<=F(4*R,ell)
            cut_tests+=1

# Finite arbitrary rough local energies on product boxes. Build positive
# core potentials with crossing interactions and compare local minima,
# including disconnected tile intersections. Verification only.
energy_tests=0
for trial in range(100):
    A={i for i in range(8) if rng.randrange(4)>0}
    if not A: continue
    tiles=[A&set(range(0,3)), A&set(range(3,6)), A&set(range(6,8))]
    tiles=[T for T in tiles if T]
    pots=[]
    for i in sorted(A):
        pots.append(((i,),tuple(F(rng.randrange(9),4) for _ in range(2))))
    for i in sorted(A):
        for j in sorted(A):
            if i<j and rng.randrange(4)==0:
                pots.append(((i,j),tuple(F(rng.randrange(9),4) for _ in range(4))))
    def H(x,P):
        return sum((v[sum(x[i]<<k for k,i in enumerate(s))] for s,v in P), F(0))
    local=[[P for P in pots if set(P[0])<=T] for T in tiles]
    crossing=[P for P in pots if not any(set(P[0])<=T for T in tiles)]
    cross_cap=sum((max(v) for _,v in crossing),F(0))
    e=4*cross_cap/max(1,len(A))+F(1,2)
    def xs(T):
        return [dict(zip(sorted(T),bits)) for bits in product(range(2),repeat=len(T))]
    xA=xs(A); mA=min(H(x,pots) for x in xA)
    mi=[min(H(x,P) for x in xs(T)) for T,P in zip(tiles,local)]
    events=[[x for x in xs(T) if H(x,P)<=m+e*len(T)/4] for T,P,m in zip(tiles,local,mi)]
    assert mA>=sum(mi)
    b=min(F(len(E),2**len(T)) for E,T in zip(events,tiles))
    assert b>0
    count=0
    for xx in product(*events):
        x={k:v for d in xx for k,v in d.items()}
        assert H(x,pots)<=mA+e*len(A)/2
        count+=1
    assert F(count,2**len(A))>=b**len(A)
    energy_tests+=1
print(f'PASS shifted periodic cut probabilities {cut_tests}, arbitrary finite product tile energy/sublevel {energy_tests}')
