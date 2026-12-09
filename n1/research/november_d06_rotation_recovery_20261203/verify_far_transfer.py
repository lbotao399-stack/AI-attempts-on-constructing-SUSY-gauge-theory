"""Exact finite controls for the four-chart physical mass spectral reduction.
Not a simulation or a proof of Wilson pressure, transfer existence or angular decay.
"""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from math import prod
N=8
V=N**3
weights=[Q(i,8) for i in [8,8,7,6,6,4,3]]
k=[(0,0,0),(1,0,0),(1,2,0),(3,0,3),(0,0,0),(2,1,2),(0,1,0)] # units pi/2
d=len(k)
A=[[Q((i+j+2)*(1+(i*j)%3),30) for j in range(d)] for i in range(d)]
Z=sum(x**N for x in weights)
mean=sum(weights[i]**N*A[i][i] for i in range(d))/Z
for i in range(d): A[i][i]-=mean
K=list(product(range(4),repeat=3))
sites=list(product(range(N),repeat=3))
def sub(i,j): return tuple((b-a)%4 for a,b in zip(k[i],k[j]))
def neg(v): return tuple(-x%4 for x in v)
def phase(p,z):
    return ((1,0),(0,1),(-1,0),(0,-1))[sum(a*b for a,b in zip(p,z))%4]
def mu_pair(i,j): return weights[i]**N*A[i][j]**2/Z
G=defaultdict(Q)
arcs=defaultdict(Q)
forward=defaultdict(Q)
static=defaultdict(Q)
assert sum(weights[i]**N*A[i][i] for i in range(d))==0
for p in K:
    for i,j in product(range(d),repeat=2):
        q=sub(i,j)
        if q not in (p,neg(p)): continue
        # Transverse Fourier amplitude of real cosine and sine, split in
        # real/imag parts so every check uses integers or rational numbers.
        cr=ci=sr=si=0
        for z in sites:
            c,s=phase(p,z); qr,qi=phase(q,z)
            cr+=c*qr; ci+=c*qi; sr+=s*qr; si+=s*qi
        polar=Q(cr*cr+ci*ci+sr*sr+si*si,V)
        assert polar==Q(V,2)*((q==p)+(q==neg(p)))
        for t in range(N):
            G[p,t]+=polar*mu_pair(i,j)*(weights[j]/weights[i])**t
    static[p]=sum(G[p,t] for t in range(N))
for i,j in product(range(d),repeat=2):
    r=weights[j]/weights[i]; p=sub(i,j); m=mu_pair(i,j)
    if r>1: continue
    for t in range(N):
        forward[p,t]+=m*r**t
        arcs[p,t]+=m*r**t
        if r<1: arcs[neg(p),t]+=m*r**(N-t)
for p in K:
    for t in range(N):
        assert G[p,t]==Q(V,2)*(arcs[p,t]+arcs[neg(p),t])
        assert 0<=forward[p,t]<=arcs[p,t]<=2*G[p,t]/V
        if t<=N//2:
            assert (t+1)*G[p,t]<=static[p]
            if t: assert G[p,t]<=G[p,t-1]
# Finite scale Chebyshev test for the physical-shell count and selected sets.
for S in (K,K[::3],K[1::3],K[:1],[]):
    for t in range(N//2+1):
        assert sum(arcs[p,t] for p in S)<=Q(2*len(S),V*(t+1))*max(static.values())
        for threshold in (Q(1,2),Q(3,4),Q(1)):
            low=sum(mu_pair(i,j) for i,j in product(range(d),repeat=2)
                    if sub(i,j) in S and threshold<=weights[j]/weights[i]<=1)
            assert threshold**t*low<=sum(forward[p,t] for p in S)
# A symmetric toy radial shell, permutation-covariant angular charts, a
# nonconstant hypercubic harmonic; equal chart sums need no equal clock atom.
points=[x for x in product(range(-2,3),repeat=4) if 2<=sum(j*j for j in x)<=5]
tot=Q(0); chart=[Q(0)]*4
for x in points:
    n=sum(j*j for j in x); psi=sum(j**4 for j in x)-Q(n*n,2)
    w=[j*j if 8*j*j>=n else 0 for j in x]
    tot+=psi
    for j in range(4): chart[j]+=Q(w[j],sum(w))*psi
assert all(x==tot/4 for x in chart)
assert sum(j*x for j,x in enumerate(chart,1))==Q(10,4)*tot
# Discrete test summation-by-parts at exact periodic phase i, real + imaginary.
values=[Q(((i*i+3*i+1)%13)-4) for i in range(N)]
def fsum(v): return (sum(v[i]*phase((1,0,0),(i,0,0))[0] for i in range(N)),
                     sum(v[i]*phase((1,0,0),(i,0,0))[1] for i in range(N)))
for _ in range(6):
    zr,zi=fsum(values); values=[values[(i-1)%N]-values[i] for i in range(N)]
    assert fsum(values)==(-zr-zi,zr-zi)
for b in [2,4,8]:
    for n in [1,2,3]:
        a=Q(1,36*3**n); n_side=36*3**(2*n)
        assert n_side*a*a==Q(1,36)
        assert 1/(n_side**3*a**5)==36**3*a
        assert a**(-2)*(a*b)**4*b**4/b==a**2*b**7
print("PASS: rational two-arc transfer, actual Fourier normalization incl. degeneracies, sparse-cell estimates, four-chart recombination, exact SBP and physical calendar.")
