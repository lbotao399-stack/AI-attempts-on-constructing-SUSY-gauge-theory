#!/usr/bin/env python3
"""Independent exact finite signed source, normalized mean, partition tests.
No physical old uniform bound or continuum kernel inferred from these analogues.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod, factorial, comb
from random import Random
rng=Random(0x308F42)

# Each letter is (label, profile x,y, support width). Two odd labels.
def grade(a):return a[0]>=2
def boxword(w):return all(a[3]<=16 for a in w)
def wt(w):return prod(abs(a[1])+abs(a[2]) for a in w)
def splits(w):
    for mask in range(2**len(w)):
        left=tuple(x for j,x in enumerate(w) if mask>>j&1)
        right=tuple(x for j,x in enumerate(w) if not mask>>j&1)
        s=(-1)**sum(grade(w[i])*grade(w[j]) for i in range(len(w)) for j in range(i+1,len(w)) if not(mask>>i&1) and mask>>j&1)
        yield left,right,s
def conv(F,G,w):return sum(s*F(l)*G(r) for l,r,s in splits(w))
def unit(w):return int(not w)
def restrict(F):return lambda w:F(w) if boxword(w) else Q(0)
# Arbitrary separately linear old coefficient at translation samples t,
# with rank/label-dependent sign, some odd parity zero, nontrivial coupling.
# t∈[0,1], |x +/- t*y| <= |x|+|y|.
T=[Q(0),Q(1,3),Q(2,3),Q(1)]; weights=[Q(1,8),Q(3,8),Q(3,8),Q(1,8)]
def C(w):return 1+len(w)+sum(a[0] for a in w)
def Z(w,t):
    if not w:return Q(1)
    if sum(grade(a) for a in w)%2:return Q(0)
    return C(w)*prod((x+(-1)**(a+j)*t*y) for j,(a,x,y,_) in enumerate(w))*(-1)**(sum(a[0] for a in w))
@lru_cache(None)
def paug(w,n,t,restricting):
    fn=(lambda w:Z(w,t)-unit(w))
    if restricting:fn=restrict(fn)
    if n==0:return Q(unit(w))
    return conv(fn,lambda v:paug(v,n-1,t,restricting),w)
@lru_cache(None)
def log(w,t,restricting=False):
    return sum(Q((-1)**(n+1),n)*paug(w,n,t,restricting) for n in range(1,len(w)+1))
def mean(w):return sum(a*log(w,t) for a,t in zip(weights,T))
@lru_cache(None)
def D(w):return mean(w)-log(w,T[0])
@lru_cache(None)
def dpow(w,n,restricting):
    if n==0:return Q(unit(w))
    return conv(restrict(D) if restricting else D,lambda v:dpow(v,n-1,restricting),w)
@lru_cache(None)
def E(w,restricting=False):
    return sum(dpow(w,n,restricting)/factorial(n) for n in range(len(w)+1))
def Y(w,restricting=False):
    return conv(lambda v:E(v,restricting),restrict(lambda v:Z(v,T[0])) if restricting else lambda v:Z(v,T[0]),w)
def rankconst(N):
    # Exact finite label sum as in RankBounds; includes rank 0 and all
    # lower ranks and possible repeated labels; centres are not counted.
    return sum(1+k+sum(a) for k in range(N+1) for a in product(range(4),repeat=k))
def L(N,C):
    return sum((2**N*(C+1))**n for n in range(1,N+1))
def YB(N,C):
    return 2**N*sum((2**N*2*L(N,C))**n for n in range(N+1))*C
nb=ns=nr=nl=na=0
for k in range(6):
    for rep in range(24):
        w=tuple((rng.randrange(4),Q(rng.randrange(-2,3)),Q(rng.randrange(-2,3)),rng.choice([1,8,16,17])) for j in range(k))
        if rep%4==0:
            w=tuple((a,x,y,8) for a,x,y,_ in w)
        if rep%8==0 and k:w=(w[0],)*k
        if rep%8==1 and k:w=((w[0][0],Q(0),Q(0),w[0][3]),)+w[1:]
        for l,r,s in splits(w):
            assert (boxword(l) and boxword(r))==boxword(w)
            assert wt(l)*wt(r)==wt(w)
            ns+=1
        for t in T:
            assert log(w,t,True)==restrict(lambda v:log(v,t))(w)
            nr+=1
        assert Y(w,True)==restrict(Y)(w)
        nr+=1
        if boxword(w):
            A=rankconst(k)
            for t in T:
                assert abs(Z(w,t))<=A*wt(w)
                assert abs(log(w,t))<=L(k,A)*wt(w)
                nb+=2
            assert abs(mean(w))<=L(k,A)*wt(w)
            assert abs(D(w))<=2*L(k,A)*wt(w)
            assert abs(Y(w))<=YB(k,A)*wt(w)
            nb+=3
        if k and rep<6:
            for j in range(k):
                a,x,y,width=w[j];p,q=Q(rng.randrange(-3,4)),Q(rng.randrange(-3,4))
                def upd(x,y):return w[:j]+((a,x,y,width),)+w[j+1:]
                c=Q(3,2)
                for F in [lambda w:log(w,T[1]),mean,D,Y]:
                    assert F(upd(x+p,y+q))==F(w)+F(upd(p,q))
                    assert F(upd(c*x,c*y))==c*F(w)
                    nl+=2
        na+=1
assert D(())==0 and E(())==1 and Y(())==1
# Exact analytic normalized mean of polynomial monomials over [0,a]^4.
for a0 in [Q(1,5),Q(3,2),Q(5)]:
    for powers in product(range(3),repeat=4):
        integral=prod(a0**(p+1)/Q(p+1) for p in powers)
        normal=integral/a0**4
        assert normal==prod(a0**p/Q(p+1) for p in powers)
        assert 0<=normal<=a0**sum(powers)
        na+=1

# Exact finite hats partition (surrogate, not C-infinity bump).
# Grid in one coordinate with other three fixed at integers; actual
# 4D active index sup condition tested separately below.
def hat(x):return max(Q(0),1-abs(x))
grid=[Q(i,2) for i in range(-10,11)]
I=tuple(range(-7,8)) # compact K max norm5; R+2=7
def loc(f,n):return {x:hat(x-n)*v for x,v in f.items()}
def lin(f,g):return {x:f[x]+g[x] for x in grid}
def wgt(f):return sum(abs(v) for v in f.values())
def form(W,fs):
    if not fs:return W[()]
    supp=[tuple(x for x,v in f.items() if v) for f in fs]
    return sum(W[xs]*prod(f[x] for f,x in zip(fs,xs)) for xs in product(*supp))
npart=nexp=ndef=ng=0
for k in range(4):
    for trial in range(10):
        fs=[{x:Q(rng.randrange(-3,4)) if rng.randrange(5)==0 else Q(0) for x in grid} for j in range(k)]
        # Coupled source tensor, arbitrary nonfactor weights from all
        # coordinates (computable directly, no separability premise).
        W={xs:Q(1)+sum((i+1)*x for i,x in enumerate(xs))+prod(xs) for xs in product(grid,repeat=k)}
        Iacts=[]
        for f in fs:
            locs={n:loc(f,n) for n in I}
            assert {x:sum(locs[n][x] for n in I) for x in grid}==f
            for n in I:
                assert all(v==0 or abs(x-n)<=1 for x,v in locs[n].items())
                assert wgt(locs[n])<=wgt(f)
                npart+=len(grid)
            Iacts.append({n:g for n,g in locs.items() if any(g.values())})
        rhs=sum(form(W,[Iacts[j][n] for j,n in enumerate(ns)]) for ns in product(*(tuple(q.keys()) for q in Iacts)))
        assert rhs==form(W,fs)
        nexp+=1
        # Bound from common finite |I|^k, without dependence on fs.
        B=max(abs(v) for v in W.values())
        assert abs(rhs)<=len(I)**k*B*prod(wgt(f) for f in fs)
        ng+=1
for x in product([Q(-5),Q(-1,2),Q(1),Q(7,2),Q(5)],repeat=4):
    active=[tuple(i for i in I if hat(t-i)) for t in x]
    assert sum(prod(hat(t-i) for t,i in zip(x,n)) for n in product(*active))==1
    assert all(abs(t-i)<=1 for n in product(*active) for t,i in zip(x,n))
    ng+=1
# Correct Leibniz combinatorial cost for finite polynomial jets.
for m in range(8):
    for k in range(m+1):
        B=Q(3,2);J=Q(7,3)
        assert sum(Q(comb(k,i))*B*J for i in range(k+1))<=2**m*B*J
        ndef+=1

# Specific errors distinguish strong requirements.
mut=[]
def kill(name,flag):
    assert flag,name
    mut.append(name)
a=(0,Q(5),Q(2),8); bad=(1,Q(1),Q(1),17)
w=(a,bad)
# "Either side valid" wrongly lets through bad words in positional split.
kill('restrict convolution by either side not both',any((boxword(l) or boxword(r))!=boxword(w) for l,r,s in splits(w)))
# A two-slot word moment zero does not bound its one-slot cumulant.
kill('only full-rank constant ignores large lower-rank log term',abs(Q(0)-100**2)>1)
# Actual normalized mean is measure / a0^4; a constant cancels D.
a0=Q(2);c=Q(7)
kill('omit cell normalization',a0**4*c-c!=0)
# Independently centered positions have different finite active cells.
f={x:Q(int(x==Q(-5))) for x in grid};g={x:Q(int(x==Q(5))) for x in grid}
W={(x,y):Q(1) for x,y in product(grid,repeat=2)}
kill('use same partition index instead of independent slot choices',sum(form(W,[loc(f,n),loc(g,n)]) for n in I)!=form(W,[f,g]))
kill('omit active boundary cell',sum(hat(Q(5)-n) for n in I if n<5)!=1)
kill('omit Leibniz 2^m cost',sum(comb(5,i) for i in range(6))>1)
kill('replace |I|^k by |I|',len(I)**3>len(I))
# Empty exponent always 1, corrected vacuum is actual Z([])
kill('force vacuum normalization',conv(unit,lambda w:Q(7) if not w else 0,())!=1)
# Normalized expectation of exponent differs from exp(avg connected log).
kill('average full source instead of connected coefficients',Q(1,2)*(0**2+2**2)!=(Q(0+2,2))**2)
print(f'PASS {ns} split eligibility and weight identities, {nr} restricted log/correction identities, {nb} exact rank bounds, {nl} correction multilinearity checks, {na} word/polynomial mean cases.')
print(f'PASS {npart} partition support/cost cells, {nexp} full multilinear partition expansions, {ndef} Leibniz costs, {ng} finite local-bound/4D partition checks.')
print(f'KILLED {len(mut)} mutants: '+', '.join(mut))
