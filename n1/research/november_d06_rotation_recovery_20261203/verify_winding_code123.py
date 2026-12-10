"""Exact tests: same-target reset for sparse parities, no prior normalizer floor, recursive cosets."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict
from functools import reduce
from math import prod,factorial
from operator import xor
from random import Random
def parity(c,x):return (c&x).bit_count()%2
def total(t):return reduce(xor,t,0)
def majority(w,c):
    masses=[sum(q for x,q in w.items() if parity(c,x)==g) for g in (0,1)]
    g=int(masses[1]>masses[0]); m=max((x for x in w if parity(c,x)==g),key=lambda x:(w[x],-x))
    return g,m,Q(masses[1-g],sum(masses))
def repair(x,rows,c):
    choices=[majority(w,c) for w in rows]
    ix=[i for i,z in enumerate(x) if parity(c,z)!=choices[i][0]]
    h={i:x[i]^choices[i][1] for i in ix}; hsum=total(h.values())
    keep=next(T for j in range(min(3,len(ix))+1) for T in combinations(ix,j) if total(h[i] for i in T)==hsum)
    J=tuple(i for i in ix if i not in keep)
    y=tuple(choices[i][1] if i in J else xi for i,xi in enumerate(x))
    assert total(x)==total(y) and len(ix)-len(J)<=3 and len(ix)-len(keep)==len(J)
    assert all(8*rows[i][y[i]]>=sum(rows[i].values()) for i in J)
    return y,J
reps=0
# Exhaustive rank-three repair of all four differences using fewer input positions.
for x in product(range(8),repeat=4):
    assert any(total(t)==total(x) for n in range(4) for t in combinations(x,n))
    reps+=1
# All weighted histories on heterogeneous spectra, all targets, including extremely small closure.
wt=0; tails=0
def validate(rows,c):
    global wt,tails
    den=prod(sum(w.values()) for w in rows);Z=defaultdict(int);tail=defaultdict(int)
    modes=[majority(w,c) for w in rows];P=sum(q for g,m,q in modes)
    # Map is injective once image, reset positions and deleted values are stored.
    seen=set()
    for x in product(*(w.keys() for w in rows)):
        w=prod(r[z] for r,z in zip(rows,x));t=total(x);Z[t]+=w
        cnt=sum(parity(c,v)!=g for v,(g,m,q) in zip(x,modes))
        y,J=repair(x,rows,c)
        rec=(y,J,tuple(x[i] for i in J));assert rec not in seen;seen.add(rec)
        for k in range(1,max(0,cnt-3)+1):tail[t,k]+=w
        wt+=1
    for t,z in Z.items():
        for k in range(1,len(rows)+1):
            # actual finite j suffix suffices. Geometric series bound in text is looser.
            upper=sum((8*P)**j/factorial(j) for j in range(k,len(rows)+1))
            assert Q(tail[t,k],z)<=upper; tails+=1
    return Q(min(Z.values()),den)
R=Random(123);rows=[{a:R.randrange(1,12) for a in (0,1,2,7)} for _ in range(5)]
for c in (1,2,3,5):validate(rows,c)
rare=[{0:10**15,1:1,2:2,4:1} for _ in range(5)]
assert validate(rare,3)<Q(1,10**30)
# Iterative short parity code at a small fixture threshold: check every posterior leaf, all targets.
def encode(x,rows,rset,t,thr,cap):
    out=[];x=tuple(x);off=[0]*len(x)
    while len(rset)>1:
        # Characters are restrictions; zero character of the subgroup must be excluded.
        cand=[c for c in range(1,8) if any(parity(c,y) for y in rset)]
        vals={c:[majority(w,c) for w in rows] for c in cand}
        c=min(cand,key=lambda c:(sum(p for g,m,p in vals[c]),c))
        if 2*sum(p for g,m,p in vals[c]) >= thr: break
        ix=tuple(i for i,v in enumerate(x) if parity(c,v)!=vals[c][i][0])
        if len(ix)>cap:return tuple(out+[('overflow',)]),None
        out.append((c,ix))
        u=[min(k for k in rset if parity(c,k)==(vals[c][i][0]^(i in ix))) for i in range(len(x))]
        nrset=tuple(k for k in rset if not parity(c,k))
        rows=[{k:w[k^v] for k in nrset} for v,w in zip(u,rows)]
        x=tuple(a^b for a,b in zip(x,u));off=[a^b for a,b in zip(off,u)];t^=total(u);rset=nrset
    return tuple(out), (rows,rset,t,off)
rr=[{v:1+((v+2*i)%5)+(22 if ((v+2*i)&3)==0 else 0) for v in range(8)} for i in range(4)]
leafcnt=0
for t in (0,3):
    for thr,cap in [(Q(3,2),2),(Q(11,4),3),(10,4),(10,1)]:
        post=defaultdict(dict); dec={}
        for a in product(range(8),repeat=3):
            x=a+(t^total(a),);sw=prod(w[v] for w,v in zip(rr,x))
            key,d=encode(x,rr,tuple(range(8)),t,thr,cap)
            post[key][x]=sw;dec[key]=d
        for key,d in dec.items():
            if d is None:continue
            rows1,K,target,offset=d
            selected={tuple(v^o for v,o in zip(z,offset)):prod(w[v] for w,v in zip(rows1,z))
                      for z in product(K,repeat=4) if total(z)==target}
            assert selected==post[key]; leafcnt+=1
print(f'PASS: {reps} exact rank-three subset resets; {wt} weighted reset/preimage histories; {tails} conditional no-floor tail checks including tiny prior closure; {leafcnt} checked affine adaptive record leaves.')
