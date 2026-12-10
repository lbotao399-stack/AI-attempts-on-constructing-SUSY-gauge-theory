"""Independent exact reviewer diagnostics; stdlib only, not an asymptotic proof."""
from pathlib import Path
from hashlib import sha1
from itertools import product, combinations
from fractions import Fraction as Q
from math import prod, comb

H=Path(__file__).resolve().parent
files=[
("r129_research","soft_residual129.md","9d4a1e644a99172f09ed3ad5409f061b3d03c0c6"),
("r129_research","SoftResidual129.lean","2a386cb5eb6e9a6b66a08deadc0ffcfa7ed2adc6"),
("r129_research","verify_soft_residual129.py","e42432f97610c420db7bee5327c0020a0b8ee941"),
("r127_research","soft127.md","8befc7180a636b7208879086355386cc75bf18de"),
("r128_research","soft_overlap128.md","c62e85ce2430048b0a5d22850f8b41f80c07ce22"),
("r128_research","soft_overlap_review128.md","5e4abbf74053b87d6d2c0f4a9980f359fa0171a7"),
("r107_research","coarse_clusters_candidate.md","f9f8b063a1907f69d3bbea3a09e2e775f8b64194"),
("d06_r78","compressed_gibbs_heatbath.md","69cec95f49d52927e6a12e564e7cd27e2de68d43")]
def gh(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for d,f,hs in files:
    assert any(p.is_file() and gh(p.read_bytes())==hs for p in (H/f,H.parent/d/f,H.parent/'r128_leads'/'flat_replay'/f)),f

# Doubled cyclic midpoints: zero=spatial link at integer time, odd=temporal.
nc=0
for n in (2**13,3*2**13,36*3**6):
    circ=2*n; c=1-n//2; b=n//17
    def dist(a,b):return min((a-b)%circ,(b-a)%circ)
    for h in (4,7,11):
        h0=5*h+5; L=b//(3*h0)
        def cuts(j):return (1-n+2*(L-j)*h0,1-2*(L-j)*h0)
        for j in sorted(set([0,L//2,L-1])):
            ell,r=cuts(j)
            for s in range(2,h+1):
                for arm in (ell,r):
                    t=(arm-s)//2
                    # All spatial edges on padded slices and temporal edges between them.
                    mids=list(range(2*t,2*(t+s+1)+1))
                    for a in mids:
                        ar=2*c-a
                        assert dist(a,arm)<2*h and dist(ar,2*c-arm)<2*h
                        assert all(dist(x,y)>2*h for x in (a,ar) for y in cuts(j+1))
                        nc+=1
    phase=lambda t: (-1 if ((c-t)//n)%2 else 1)
    ap=lambda t,v: (-1 if not 0<=t+v<n else 1)
    for t in range(n):
        rt=(c-t)%n
        assert phase(t)*phase(rt)==1
        for v in (-1,1):
            assert ap(t,v)==phase(t)*phase((t+v)%n)*ap(rt,-v)
# Full surface of elementary plaquettes touching a switched edge but not internal.
shell=0
for s in (2,3,4,6):
    def inside(x):return all(1<=v<=s for v in x)
    def step(x,a):return tuple(v+(k==a) for k,v in enumerate(x))
    count=0
    for x in product(range(s+1),repeat=4):
        for i,j in combinations(range(4),2):
            i1,j1=step(x,i),step(x,j)
            v=[x,i1,step(i1,j),j1]
            hits=sum(inside(v[q]) and inside(v[(q+1)%4]) for q in range(4))
            if 0<hits<4:
                assert hits==1 and all(all(0<=z<=s+1 for z in pt) for pt in v)
                count+=1
    assert count==24*(s-1)*s*s
    assert s**4-(s-2)**4<=8*s**3
    shell+=count

# Independent sign-count interlacing: exact rational congruence pivots on ordered
# Gram matrices of a nonsymmetric tridiagonal operator with two boundary-supported
# terms (one row plus one column), over noncommuting rational backgrounds.
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def rank(a):
    a=[[Q(x) for x in r] for r in a]; i=0
    for j in range(len(a[0])):
        piv=next((k for k in range(i,len(a)) if a[k][j]),None)
        if piv is None: continue
        a[i],a[piv]=a[piv],a[i]
        for l in range(i+1,len(a)):
            z=a[l][j]/a[i][j]
            a[l]=[v-z*w for v,w in zip(a[l],a[i])]
        i+=1
    return i
def neg(a,t):
    a=[[Q(x)-(t if i==j else 0) for j,x in enumerate(row)] for i,row in enumerate(a)]
    count=0
    for i in range(len(a)):
        q=a[i][i]
        if not q:return None
        count+=q<0
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):a[j][k]-=a[j][i]*a[i][k]/q
    return count
ne=0
for seed in range(4):
    n=8
    d=[[((3+((i+seed)%4)) if i==j else (1+seed%2 if i==j+1 else (-2 if j==i+1 else 0))) for j in range(n)] for i in range(n)]
    dp=[row[:] for row in d]; dp[3][7]+=3; dp[0][3]-=3; dp[3][0]+=1+seed
    g,gp=(mm(tr(z),z) for z in (d,dp))
    diff=lambda u,v:[[x-y for x,y in zip(l,r)] for l,r in zip(u,v)]
    re=rank(diff(dp,d)); rk=rank(diff(gp,g))
    assert 0<rk<=2*re<=4 and mm(g,gp)!=mm(gp,g)
    for i in range(100):
        t=Q(3*i+1,3)
        a,b=neg(g,t),neg(gp,t)
        if a is None or b is None:continue
        assert abs(a-b)<=rk
        ne+=1
    # B^2=200 dominates both spectra by absolute row sum.
    assert max(sum(map(abs,row)) for m in (g,gp) for row in m)<200
    def traces(m):
        I=[[Q(i==j) for j in range(n)] for i in range(n)]
        p=[[x-Q(y,200) for x,y in zip(u,v)] for u,v in zip(I,m)]
        z=I
        for j in range(1,8):
            z=mm(z,p)
            yield sum(z[i][i] for i in range(n))/j
    cum=Q(0); harmonic=Q(0)
    for j,(a,b) in enumerate(zip(traces(g),traces(gp)),1):
        cum+=a-b; harmonic+=Q(1,j)
        assert abs(cum)<=rk*harmonic

# Tilt applies ONLY to initial endpoint. Include a positive-mass zero of the score,
# two selected mass strata, and a hard-zero bad orientation. Complex pairs in Q^2.
bits=list(product((0,1),repeat=3))
norm=lambda z:sum(x*x for x in z)
sub=lambda x,y:tuple(a-b for a,b in zip(x,y))
def distlaw(p):return {b:prod(q if v else 1-q for v,q in zip(b,p)) for b in bits}
nfl=0; zero=0; tot=Q(0)
for m,pm,q in [(0,Q(1,11),[Q(1,4),Q(3,7),Q(2,5)]),(1,Q(10,11),[Q(2,3),Q(1,6),Q(3,8)])]:
    for bad,pbad in ((0,Q(1)),(1,Q(0))):
        if pbad==0:continue # gated bad bit, never resampled
        ps=distlaw(q)
        f={b:(Q(b[0]*(1+2*b[1])-b[2]),Q(b[2]*m-b[0]*b[1])) for b in bits}
        mu=tuple(sum(ps[b]*f[b][i] for b in bits) for i in (0,1))
        e=sum(ps[b]*norm(f[b]) for b in bits); v=e-norm(mu)
        redraw=sum(ps[x]*ps[y]*norm(sub(f[x],f[y])) for x in bits for y in bits)
        risk=sum(ps[x]*ps[y]*min(norm(f[x]),norm(sub(f[x],f[y]))) for x in bits for y in bits if norm(f[x]))
        assert risk<redraw==2*v and sum(ps[b] for b in bits)==1
        zero+=sum(not norm(f[b]) for b in bits)
        for k in range(4):
            for A in combinations(range(3),k):
                twist=lambda b:tuple((1-x if i in A else x) for i,x in enumerate(b))
                M=prod(max(q[i]/(1-q[i]),(1-q[i])/q[i]) for i in A)
                assert all(ps[twist(x)]<=M*ps[x] for x in bits)
                charge=sum(ps[b]*norm(sub(f[b],f[twist(b)])) for b in bits)
                assert charge<=2*(1+M)*v
                nfl+=1
        # All signs can be touched while any actual nonconstant orbit-only
        # predictor (here the observed mass m) would be preserved exactly.
        assert sum(ps[b]*ps[tuple(1-x for x in b)] for b in bits)>0
        tot+=pm*pbad*e
assert tot>0 and zero>=2
for n in (25,71,105):
    for a in range(6,n,7):
        for k in range(1,min(5,a//2+1)):
            assert Q(comb(a,k),comb(n,k))>=Q(a,2*n)**k
print(f"PASS 8 frozen pins; {nc} actual doubled-midpoint collar tests and AP reflection signs; {shell} boundary faces; {ne} exact rational Gram inertia thresholds and 28 variation bounds; {nfl} orbit-chosen deterministic batch tests, original-only score tilt with a zero atom and observed mass mixture.")
