"""Independent checks of actual source-weighted orientation decomposition.
Discrete finite diagnostics; no sampling claim for continuum Wilson/SYM.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict
from math import prod, comb
from random import Random
p=Path(__file__).resolve().parent
pins={
 'r128_research/soft_overlap128.md':'c62e85ce2430048b0a5d22850f8b41f80c07ce22',
 'r128_research/SoftOverlap128.lean':'3b5ce088add282e40c530dca5053acf153ab7ab9',
 'r128_research/verify_soft_overlap128.py':'c7709cc4381219e5ad50c698cab6701efcc3232f',
 'r127_research/soft127.md':'8befc7180a636b7208879086355386cc75bf18de',
 'r127_research/soft_review127.md':'93d0a0e46fec34f2e77c236c30bc1df4382a2c33',
 'r127_research/soft_overlap_crossreview127.md':'a6479e6130330aaf3042ef60c235efa9e580819b',
 'r107_research/coarse_clusters_candidate.md':'f9f8b063a1907f69d3bbea3a09e2e775f8b64194',
 'd06_r78/compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43'}
for f,h in pins.items():
    z=p/Path(f).name
    if not z.exists():z=p.parent/f
    b=z.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Genuine finite local Markov ribbon with source f_j the *actual* conditional
# expectation of F, not a prescribed Walsh polynomial. Nonattractive and
# forbidden relative signs permitted in a gated pair term.
n=8
D=((0,1,2,3),(2,3,4),(3,4,5,6),(5,6,7),(5,6))
S=list(product((-1,1),repeat=n))
source=lambda s:2*s[0]+3*s[0]*s[1]*s[2]-s[2]
def fac(s,i):
    x=tuple(s[j] for j in D[i])
    if i==0:return 1+2*int(x[0]!=x[-1])+int(x[0]==x[1])
    if i==1:return 2+3*int(x[0]==x[1])+5*int(x[1]!=x[2])
    if i==2:return 1+5*int(x[0]*x[1]==x[2]*x[3])+3*int(x[1]!=x[3])
    if i==3:return 1+2*int(x[0]==x[1])+4*int(x[0]!=x[2])
    return int(x[0]!=x[1])
wt={s:prod(fac(s,i) for i in range(len(D))) for s in S}
Z=sum(wt.values())
def key(s,I):return tuple(s[i] for i in I)
def conditional(vals,I):
    den=defaultdict(int); num=defaultdict(Q)
    for s,w in wt.items():
        den[key(s,I)]+=w;num[key(s,I)]+=w*vals[s]
    return {s:num[key(s,I)]/den[key(s,I)] if den[key(s,I)] else Q(0) for s in S}
F={s:source(s) for s in S}
f=conditional(F,(3,4))
g=conditional(f,(5,6))
assert g==conditional(F,(5,6))
assert all(f[s]==-f[tuple(-x for x in s)] for s in S)
e=sum(wt[s]*f[s]**2 for s in S)/Z
en=sum(wt[s]*g[s]**2 for s in S)/Z
assert e>en
mins=[min(fac(s,i) for s in S) for i in range(len(D))]
def components(A):
    groups=[{v} for v in range(n)]
    for i in A:
        hit=[g for g in groups if not g.isdisjoint(D[i])]
        groups=[g for g in groups if g not in hit]+[set.union(*hit)]
    return tuple(sorted(tuple(sorted(g)) for g in groups))
H=defaultdict(dict)
for mask in range(1<<len(D)):
    A=tuple(i for i in range(len(D)) if mask>>i&1)
    C=components(A)
    for s in S:
        w=prod(fac(s,i)-mins[i] if i in A else mins[i] for i in range(len(D)))
        if not w:continue
        r=tuple(tuple(s[i]*s[c[0]] for i in c) for c in C)
        b=tuple(s[c[0]] for c in C)
        # All positive residual orientation assignments appear in H with
        # equal Boltzmann weights per full cube of free component bits.
        H[(A,C,r)][b]=(w,f[s],s)
assert sum(w for B in H.values() for w,_,_ in B.values())==Z
discard=retained=Q(0); nonempty=0
for (A,C,r),B in H.items():
    assert len(B)==2**len(C) and len({w for w,_,_ in B.values()})==1
    J={i for i,c in enumerate(C) if set(c)&{5,6}}
    w=next(iter(B.values()))[0]
    discarded=kept=Q(0)
    for mask in range(1<<len(C)):
        indices={i for i in range(len(C)) if mask>>i&1}
        z=sum(v*prod(b[i] for i in indices) for b,(_,v,_) in B.items())/len(B)
        if len(indices)%2==0:assert z==0
        if indices<=J:kept+=z*z
        else:discarded+=z*z
    local=sum(v*v for _,v,_ in B.values())/len(B)
    assert local==discarded+kept
    # Independent direct averaging in H, revealing the actual read bits
    # is the exact kept Walsh norm; no assumption about f's dependence.
    G=defaultdict(list)
    for b,(_,v,s) in B.items():G[key(s,(5,6))].append(v)
    assert sum(sum(v)**2/len(v) for v in G.values())/len(B)==kept
    retained+=Q(w*len(B),Z)*kept;discard+=Q(w*len(B),Z)*discarded
    nonempty+=discarded>0
assert nonempty>0 and discard>0 and discard==e-retained and retained>=en

# Temporal axial chart on a *periodic* four-slice graph with retained seam
# links, two reflected slabs [0,1] and [3,2], three spatial sites in a ring.
# Q8 is a concrete subgroup of noncommuting SU(2), finite Haar uniform.
units=(1,2,3,4,-1,-2,-3,-4)
def mul(a,b):
    s=(1 if a>0 else -1)*(1 if b>0 else -1);a,b=abs(a),abs(b)
    if a==1:return s*b
    if b==1:return s*a
    if a==b:return -s
    tab={(2,3):4,(3,4):2,(4,2):3,(3,2):-4,(4,3):-2,(2,4):-3}
    return s*tab[a,b]
def inv(a):return a if abs(a)==1 else -a
def w(*v):
    p=1
    for a in v:p=mul(p,a)
    return p
def tr(a):return a if abs(a)==1 else 0
M=3
def gauge(T,S,L):
    return ({(t,x):w(L[t,x],v,inv(L[(t+1)%4,x])) for (t,x),v in T.items()},
            {(t,x):w(L[t,x],v,inv(L[t,(x+1)%M])) for (t,x),v in S.items()})
def chart(T,S):
    anc=tuple(T[0,x] for x in range(M))+tuple(inv(T[2,x]) for x in range(M))
    L={(t,x):1 for t,x in T}
    for x in range(M):L[1,x]=anc[x];L[2,x]=anc[M+x]
    T0,S0=gauge(T,S,L)
    assert {T0[t,x] for t in (0,2) for x in range(M)}=={1}
    xs=tuple((S0[t,x],w(S0[u,x],inv(S0[t,x]))) for t,u in ((0,1),(3,2)) for x in range(M))
    return anc,xs,tuple(T0[t,x] for t in (1,3) for x in range(M))
def unchart(anc,xs,ts):
    T={(t,x):1 for t,x in product(range(4),range(M))}
    S={}
    for i,(t,u) in enumerate(((0,1),(3,2))):
        for x in range(M):
            v,p=xs[i*M+x]
            S[t,x]=v;S[u,x]=mul(p,v)
    for i,t in enumerate((1,3)):
        for x in range(M):T[t,x]=ts[i*M+x]
    L={(t,x):1 for t,x in T}
    for x in range(M):L[1,x]=inv(anc[x]);L[2,x]=inv(anc[M+x])
    return gauge(T,S,L)
def plaq(T,S,t,x):
    y=(x+1)%M;u=(t+1)%4
    return w(T[t,x],S[u,x],inv(T[t,y]),inv(S[t,x]))
def reflect(T,S):
    return ({(t,x):inv(T[(2-t)%4,x]) for t,x in T},
            {(t,x):S[3-t,x] for t,x in S})
rng=Random(41288)
for _ in range(30):
    T={i:rng.choice(units) for i in product(range(4),range(M))}
    S={i:rng.choice(units) for i in T}
    anc,xs,ts=chart(T,S)
    assert unchart(anc,xs,ts)==(T,S)
    assert chart(*reflect(T,S))==(anc[M:]+anc[:M],xs[M:]+xs[:M],tuple(map(inv,ts)))
    assert tuple(tr(plaq(T,S,t,x)) for t in (0,2) for x in range(M))==tuple(tr(p) for v,p in xs)
    for mask in product((0,1),repeat=2*M):
        ys=list(xs)
        for x in range(M):
            a,b=ys[x];c,d=ys[M+x]
            ys[x]=(c if mask[2*x] else a,d if mask[2*x+1] else b)
            ys[M+x]=(a if mask[2*x] else c,b if mask[2*x+1] else d)
        T1,S1=unchart(anc,ys,ts)
        for x in range(M):
            assert sorted(tr(plaq(T1,S1,t,x)) for t in (0,2))==sorted(tr(plaq(T,S,t,x)) for t in (0,2))
    # Arbitrary ancillary tree variables give gauge-equivalent originals,
    # even for the seam plaquettes, when the physical chart stays fixed.
    V,U=unchart(tuple(rng.choice(units) for a in anc),xs,ts)
    assert [tr(plaq(V,U,t,x)) for t,x in T]==[tr(plaq(T,S,t,x)) for t,x in T]

# Exact product-Haar push-forward for one open plaquette with two anchored
# time trees: all 8^4 input coordinate choices produce different ancillary,
# base-link, increment tuples. Noncommutation is preserved.
seen=set()
for a,b,u,v in product(units,repeat=4):
    z=w(a,v,inv(b));inc=w(z,inv(u))
    seen.add((a,b,u,inc))
assert len(seen)==8**4

# Exact random-translates sampling under a highly correlated invariant
# synthetic field, square-score density. Sample indices drawn uniformly
# without replacement. Entire bad-fraction tilt uses one density bound.
N=12
states=[]
for B,L in [((0,1,4),1),((1,6,11),3),((2,3,4,5,6,7,8),5),((),2)]:
    for t in range(N):
        states.append((frozenset((j+t)%N for j in B),L))
scores=sum(L*L for _,L in states)
for k in range(1,5):
    total=0
    for inds in combinations(range(N),k):
        total+=sum(L*L for B,L in states if set(inds)<=B)
    frac=Q(total,scores*comb(N,k))
    assert frac==sum(Q(L*L*comb(len(B),k),scores*comb(N,k)) for B,L in states)
    for B,L in states:
        if len(B)>=2*k:assert Q(comb(len(B),k),comb(N,k))>=Q(len(B),2*N)**k
assert all(sum(L*L for B,L in states if t in B)==sum(L*L*len(B) for B,L in states)/N for t in range(N))
print(f'PASS {len(pins)} input pins; true conditional source Markov/Walsh loss {discard} >0 in {nonempty} orbit families; {30*2**(2*M)} partial chart swaps with reconstructed periodic seams; 4096 exact product-Haar tuples; correlated random spatial translate sampling.')
