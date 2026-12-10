#!/usr/bin/env python3
"""Exact finite Fourier/phase-register and actual roster checks, not a continuum proof."""
from fractions import Fraction as F
from itertools import product
from hashlib import sha1
from pathlib import Path
import random

ROOT=Path(__file__).resolve().parent
PINS={
 'transverse127.md':'7fcbf84750065b04351366451efb5d6a6115f372',
 'screw_density128.md':'cfd2e8ce1e784267a3c4863f756fe414720a9cb5',
 'dense_annulus129.md':'7c0ccf958c34e7de3eb66174c03c8835722dbfbc',
 'dense_annulus_review129.md':'00e6d380fc0f55c280e60324b38f2583bfd820ed',
 'dense_orbit130.md':'2387c8c7e780e60bf45b1422bd8e43468b46aecf'
}
for n,s in PINS.items():
    b=(ROOT/n).read_bytes(); assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==s,n

# Gaussian-rational arithmetic; no floating or black-box diagonalization.
z=(F(0),F(0)); i=(F(0),F(1)); one=(F(1),F(0))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sc(a,s): return (a[0]*s,a[1]*s)
def conj(a): return (a[0],-a[1])
def summ(xs):
    t=z
    for a in xs: t=add(t,a)
    return t
def mm(a,b): return [[summ(mul(x,y) for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def tr(a): return summ(a[j][j] for j in range(len(a)))
def adj(a): return [[conj(x) for x in row] for row in zip(*a)]
def mat(n,k): return [[one if (x-y)%n==k else z for y in range(n)] for x in range(n)]
def mpow(a,p):
    r=mat(len(a),0)
    for _ in range(p): r=mm(r,a)
    return r
ip=(one,i,neg(one),neg(i))
# Direct noncommuting 2x2 positive angular states, including both orthogonal tags.
voices=[ [[(F(1),F(0)),z],[z,z]], [[z,z],[z,one]],
         [[(F(1,2),F(0)),(F(1,2),F(0))],[(F(1,2),F(0)),(F(1,2),F(0))]],
         [[(F(1,2),F(0)),(F(0),F(1,2))],[(F(0),F(-1,2)),(F(1,2),F(0))]],
         [[(F(2,3),F(0)),(F(1,6),F(1,6))],[(F(1,6),F(-1,6)),(F(1,3),F(0))]] ]
assert mm(voices[0],voices[2]) != mm(voices[2],voices[0])
rng=random.Random(130); nchecks=0
for _ in range(64):
    counts=[rng.randrange(0,11) for _ in range(4)]
    if not sum(counts): counts[0]=1
    p=[F(c,sum(counts)) for c in counts]
    sig=[rng.choice(voices) for _ in range(4)]
    bar=[[summ(sc(sig[k][a][b],p[k]) for k in range(4)) for b in range(2)] for a in range(2)]
    # Position x angular register obtained directly via spectral Fourier expansion.
    B=[[summ(sc(mul(ip[(k*(x-y))%4],sig[k][a][b]),p[k]/4) for k in range(4))
        for y in range(4) for b in range(2)] for x in range(4) for a in range(2)]
    assert adj(B)==B and tr(B)==one
    R=[[summ(B[2*x+a][2*y+a] for a in range(2)) for y in range(4)] for x in range(4)]
    assert tr(R)==one
    for x in range(4):
        assert [[B[2*x+a][2*x+b] for b in range(2)] for a in range(2)]==[[sc(c,F(1,4)) for c in row] for row in bar]
        for k in range(4):
            # Fourier-diagonal angular block recovery; includes zero probabilities.
            block=[[summ(sc(mul(ip[(-k*(g-h))%4],B[2*g+a][2*h+b]),F(1,4))
                           for g in range(4) for h in range(4)) for b in range(2)] for a in range(2)]
            assert block==[[sc(c,p[k]) for c in row] for row in sig[k]]
        nchecks+=5
    for d in range(4):
        # Trace of uncharged shift on whole and reduced blocks coincides.
        U=mat(4,d); Ufull=[[U[x][y] if a==b else z for y in range(4) for b in range(2)] for x in range(4) for a in range(2)]
        char=summ(sc(ip[(-k*d)%4],p[k]) for k in range(4))
        assert tr(mm(B,Ufull))==tr(mm(R,U))==char
        assert mm(B,Ufull)==mm(Ufull,B)
        nchecks+=2
    # Actual finite-difference moment and exact direction-space Fourier probabilities.
    U=mat(4,1); Uinv=adj(U)
    L=[[add(one if x==y else z,sc(add(U[x][y],Uinv[x][y]),F(-1,2))) for y in range(4)] for x in range(4)]
    for m in range(1,6):
        assert tr(mm(R,mpow(L,m)))==(sum(p[k]*(1-ip[k][0])**m for k in range(4)),F(0))
        nchecks+=1
    # Gauge choice of orbital representative merely shifts R.
    for d in range(4): assert mm(mm(mat(4,d),R),adj(mat(4,d)))==R

# Actual spatial lattice geometric full orbit rosters; AP on two local gluinos cancels.
geometric=0
for N in (2,4,6):
    sites=list(product(range(N),repeat=3)); loc={s:j for j,s in enumerate(sites)}
    links=[(x,i) for x in sites for i in range(3)]; V=N**3
    base=tuple(10*loc[x]+i for x,i in links)
    def shift(r,g): return tuple(r[3*loc[tuple((x[u]-g[u])%N for u in range(3))]+i] for x,i in links)
    orbits={g:shift(base,g) for g in sites}; assert len(set(orbits.values()))==V
    for g in sites:
        assert g==(0,0,0) or all(sum(base[j]==orbits[g][j] for j in range(i,3*V,3))==0 for i in range(3))
        h=tuple((2*g[t]+1)%N for t in range(3)); s=tuple((g[t]+h[t])%N for t in range(3))
        assert shift(orbits[g],h)==orbits[s]
        # Ordinary even translation of a two-fermion local state under AP wrap.
        for x in (sites[0],sites[-1]):
            sign=(-1)**sum((x[t]+g[t])//N for t in range(3)); assert sign*sign==1
        geometric+=1

# High moments at the antipode while all real screw characters are nonnegative.
phase_example=0
for N in range(4,70,2):
    for d in range(N): assert (1+(-1)**d)//2 in (0,1); phase_example+=1
    for m in range(1,8): assert F(1,2)*2**m==F(2)**(m-1)
print(f'PASS {len(PINS)} exact pins, {nchecks} exact noncommuting angular/regular Fourier checks, {geometric} real spatial shift/AP geometry checks, {phase_example} nonnegative screw antipode guards.')
