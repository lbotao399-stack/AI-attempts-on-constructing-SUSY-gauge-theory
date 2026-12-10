"""Exact finite bookkeeping for R116, not a Wilson ensemble or continuum proof."""
from fractions import Fraction as Q
from itertools import product, permutations
from functools import lru_cache
from random import Random

rng = Random(116)
def add(a,b): return (a[0]+b[0], a[1]+b[1])
def sub(a,b): return (a[0]-b[0], a[1]-b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def sc(x,a): return (x*a[0], x*a[1])
def conj(a): return (a[0], -a[1])
def n2(a): return a[0]*a[0]+a[1]*a[1]
def ip(a,b): return mul(a,conj(b))[0]
def cs(xs):
    out = (0,0)
    for x in xs: out = add(out,x)
    return out
def rc(): return (Q(rng.randint(-4,4),rng.randint(1,4)),Q(rng.randint(-4,4),rng.randint(1,4)))

# Direct trace of a finite centered reflected pair vs common intrinsic pad.
# No approximation: all powers and sums are rational.
reflected = masks = shifted = high = 0
for _ in range(30):
    n=3
    lam=[Q(5,6),Q(2,3),Q(1,3)]
    L=4
    N=22
    t=10
    Z=sum(x**N for x in lam)
    A=[[rc() for i in range(n)] for j in range(n)]
    G=[[rc() for i in range(n)] for j in range(n)]
    pad=lambda M: [[sc(lam[j]**(L//2)*lam[i]**(L//2),M[j][i]) for i in range(n)] for j in range(n)]
    P,QG=pad(A),pad(G)
    D=[[sub(P[j][i],QG[j][i]) for i in range(n)] for j in range(n)]
    # Expand Tr[X^(N-t-L) D* X^(t-L) D].
    value=sum((lam[i]**(N-t-L)*lam[j]**(t-L)*n2(D[j][i]) for i,j in product(range(n),repeat=2)),Q(0))/Z
    terms={(i,j):lam[i]**N*(lam[j]/lam[i])**t*n2(sub(A[j][i],G[j][i]))/Z for i,j in product(range(n),repeat=2)}
    assert value==sum(terms.values(),Q(0))
    reflected+=1
    assert value>=0
    # Restrict every subset of all forward pairs, including exact ties.
    forward=[(i,j) for i,j in terms if lam[j]<=lam[i]]
    for bits in product((0,1),repeat=len(forward)):
        M=[ij for ij,b in zip(forward,bits) if b]
        if not M: continue
        lower=min((lam[j]/lam[i])**t for i,j in M)
        raw=sum((lam[i]**N*n2(sub(A[j][i],G[j][i]))/Z for i,j in M),Q(0))
        assert lower*raw<=value
        masks+=1
    for i,j in product(range(n),repeat=2):
        q=lam[j]/lam[i]
        u=A[j][i]
        pos=sc(lam[j]**(L//2-1)*lam[i]**(L//2+1),u)
        neg=sc(lam[j]**(L//2+1)*lam[i]**(L//2-1),u)
        assert sc(1/(2*lam[j]**(L//2)*lam[i]**(L//2)),sub(pos,neg))==sc((1/q-q)/2,u)
        shifted+=1
    # High-forward-gap tail via Cauchy-Schwarz with true t0 damping.
    t0=4
    threshold=Q(4,5)
    high_pairs=[(i,j) for i,j in forward if lam[j]/lam[i]<threshold]
    lhs=cs(sc(lam[i]**N*(lam[j]/lam[i])**t/Z,mul(A[j][i],conj(G[j][i]))) for i,j in high_pairs)
    an=sum((lam[i]**N*(lam[j]/lam[i])**t0*n2(A[j][i])/Z for i,j in forward),Q(0))
    gn=sum((lam[i]**N*(lam[j]/lam[i])**t0*n2(G[j][i])/Z for i,j in forward),Q(0))
    assert n2(lhs)<=threshold**(2*(t-t0))*an*gn
    high+=1

spatial = accounts = zero = lowmask = 0
for _ in range(480):
    u=rc()
    # Roots of unity are exact rational Cartesian pairs.
    for phase in ((1,0),(0,1),(-1,0),(0,-1)):
        assert sc(Q(1,2),sub(mul(phase,u),mul(conj(phase),u)))==mul((0,phase[1]),u)
        spatial+=1
    # Real normalized transfer Ward pair: y=i v.S/k, z=-vv.S/k^2.
    sig=Q(rng.randint(0,7),rng.randint(1,6))
    a,y,z=rc(),rc(),rc()
    b=add(sc(sig,a),y)
    d=add(sc(sig,y),z)
    assert sig**2*n2(a)-n2(y)==ip(b,sub(sc(sig,a),y))
    assert n2(z)-sig**2*n2(y)==ip(d,sub(z,sc(sig,y)))
    accounts+=2
    y0=sc(-sig,a); z0=sc(sig**2,a)
    assert add(sc(sig,a),y0)==(0,0) and add(sc(sig,y0),z0)==(0,0)
    if n2(a): zero+=1
    # Actual four-coordinate multiplier norm: temporal odd shift real,
    # spatial centered differences imaginary.
    v=[Q(rng.randint(-8,8),8) for _ in range(3)]
    S=[rc() for _ in range(4)]
    B=add(sc(sig,S[0]),cs(mul((0,v[j]),S[j+1]) for j in range(3)))
    assert n2(B)<=(sig**2+sum(x*x for x in v))*sum(n2(s) for s in S)
    lowmask+=1

# Exact tensor Reynolds symmetrization for signed permutations of a 4-cell.
# The configurations below are abstract finite vectors; this checks the
# gauge/cube averaging algebra, not the Haar divergence in the text.
G=[(p,s) for p in permutations(range(4)) for s in product((-1,1),repeat=4)]
def act(g,x):
    p,s=g
    return tuple(s[i]*x[p[i]] for i in range(4))
def inv(g):
    p,s=g
    pi=tuple(p.index(i) for i in range(4))
    return pi,tuple(s[pi[i]] for i in range(4))
def tf(g,f):
    p,s=g
    return tuple(tuple(s[i]*s[j]*f[p[i]][p[j]] for j in range(4)) for i in range(4))
def raw(x):
    return tuple(tuple((i+2)*(j+3)*x[(i+j)%4]+x[i]*x[j]+i-j for j in range(4)) for i in range(4))
inverses=[inv(g) for g in G]
@lru_cache(None)
def reynolds_without_denominator(x):
    result=[[0]*4 for _ in range(4)]
    for g,gi in zip(G,inverses):
        y=tf(g,raw(act(gi,x)))
        for i,j in product(range(4),repeat=2): result[i][j]+=y[i][j]
    return tuple(tuple(row) for row in result)
tensor=0
x=(1,-2,3,-4)
f=reynolds_without_denominator(x)
for g in G:
    assert act(inv(g),act(g,x))==x
    assert reynolds_without_denominator(act(g,x))==tf(g,f)
    tensor+=16
# A genuinely noncovariant raw fixture whose averaged tensor is nonzero.
assert raw(act(G[-1],x))!=tf(G[-1],raw(x)) or any(raw(act(g,x))!=tf(g,raw(x)) for g in G)
assert any(z for row in f for z in row)
print(f"R116 exact PASS: {reflected} traces, {masks} forward subset masks, {shifted} padded time shifts, {high} high-gap tail weights, {spatial} transverse shifts, {accounts} complex accounts, {zero} nonzero conserved chains, {lowmask} joint derivative bounds, {tensor} cube tensor projection entries")
