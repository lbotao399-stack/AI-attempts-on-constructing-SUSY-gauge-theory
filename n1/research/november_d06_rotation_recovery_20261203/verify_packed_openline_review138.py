"""Independent R138 controls. A determinant dimer gas is not a Wilson model."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from itertools import product
from math import prod
from random import Random

scope = 'n1/research/november_d06_rotation_recovery_20261203'
hist = 'n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md'
alias = 'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/strict_subpole_mass_derivatives/input/critical_mass_subpole_signed_chessboard.md'
here = Path(__file__).resolve().parent
roots = (here, *here.parents, here.parent / 'r137_leads/replay_repo')
pins = {
  'haar_ball_wilson_graphs.md':'be4e1b97b58210697fd03a5f1034b26dd486e17d',
  'instantaneous_window137.md':'16cf5d7f282cb7628dad59de43e33822b77a3940',
  'propagated_short137.md':'b4811570ede8878ce9fef37165e70deb24cce694',
  'relative_poisson137.md':'e732279fef55e70e34c67af5a9b82a6676ac15c4',
  hist:'f2f17d338387bba7ef075c905fcffe116fae9151'}
for n, h in pins.items():
    candidates = (hist,alias) if n==hist else (n, scope+'/'+n)
    bs = (p.read_bytes() for r in roots for n0 in candidates if (p:=r/n0).is_file())
    assert any(sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()==h for b in bs), n
def qm(u,v):
    t,a,b,c=u; s,x,y,z=v
    return (t*s-a*x-b*y-c*z,t*x+s*a+b*z-c*y,t*y+s*b+c*x-a*z,t*z+s*c+a*y-b*x)
def n2(v):return sum(x*x for x in v)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(c,a):return tuple(c*x for x in a)
unit=(1,0,0,0); s=Q(3,5); w=Q(4,5)
rng=Random(1729)
# H_ij=eps X_i and H_ji=eps X_j on each dimer. Two identical copies
# make its positive square determinant density exactly 1-eps² X_i X_j.
# The E_nu of a product of distinct dimer weights equals 1. An O(1)
# sup bound on the joint density fails at many dimers; the holonomy
# still has a support-priced bound. Interleave the distinct dimers
# within a noncommutative path; unsigned summation on touched signs
# and exact averaging on untouched are a different order of operation.
nword=0; nmark=0; npos=0; nchanged=0
for n in (4,6,8):
 for d in range(3):
    ids=list(range(n)); rng.shuffle(ids)
    pairs=tuple(zip(ids[:n//2],ids[n//2:]))
    u=(Q(1,8),Q(1,5),Q(1,4))[d]**2
    axes=[1+rng.randrange(3) for _ in ids]; axes[:2]=[1,2]
    orient=[rng.choice((-1,1)) for _ in ids]; order=list(range(n)); rng.shuffle(order)
    sumw=(0,0,0,0); free=(0,0,0,0); Z=0
    arr=[]
    for x in product((-1,1),repeat=n):
       word=unit
       for j in order:
           v=tuple([s]+[(int(k==axes[j])*w*orient[j]*x[j]) for k in (1,2,3)])
           word=qm(word,v)
       assert n2(word)==1
       weight=prod(1-u*x[a]*x[b] for a,b in pairs)
       assert weight>0
       Z+=weight
       sumw=plus(sumw,scale(weight,word)); free=plus(free,word); arr.append((x,word))
    assert Z==2**n and scale(Q(1,Z),free)==(s**n,0,0,0)
    mean=scale(Q(1,Z),sumw)
    assert n2(mean)<=(s*s+u)**n; nword+=1
    nchanged+=mean!=(s**n,0,0,0)
    for mask in range(1<<len(pairs)):
        chosen=[pairs[k] for k in range(len(pairs)) if (mask>>k)&1]
        m=(0,0,0,0); positive=(0,0,0,0); expected=0
        for x,word in arr:
            coeff=prod(x[a]*x[b] for a,b in chosen)
            m=plus(m,scale(coeff,word))
            # Nonnegative shifted walk weights (can vanish), denominator
            # E[A] instead of sup A; support may contain 2*len(chosen).
            A=prod(1-x[a]*x[b] for a,b in chosen)
            expected+=A; positive=plus(positive,scale(A,word))
        assert n2(positive)<=expected**2*s**(2*(n-2*len(chosen))); npos+=1
        assert n2(scale(Q(1,2**n),m))<=s**(2*(n-2*len(chosen))); nmark+=1
assert nchanged
# Rational checks of the fully resummed denominator and numerator cost:
# sum_(k>=2) t^k/k <= t²/[2(1-t)]. Never test a truncated series
# as if it were an upper bound on the entire tail.
nbudget=0; nshift=0
for beta in range(10,65):
    rho=Q(1,beta**3); gap=Q(1,beta**2); s0=1-gap
    cost=lambda q: 6*q*q/(1-q)
    assert rho/s0<=Q(1,2)
    assert cost(rho)+cost(rho/s0)<=gap/2
    nbudget+=1
    # A constant (small) rho now works, not a separately tuned rho=beta^-3:
    r0=Q(1,100)
    shifted=24*gap*(r0/s0)**2/(1-r0/s0)
    assert shifted<gap/2
    for k in (2,3,4,13,25,64):
        assert s0**-k-1 <= k*gap*s0**-k
        nshift+=1
    if beta>=32:
        assert cost(r0)>gap/2  # crude denominator lower bound no longer suffices
assert (1+Q(1,16))**128>1000  # true worst positive relative density for 128 dimers
print(f'OK: {len(pins)} authentic pins; {nword} normalized noncommuting determinant dimer words ({nchanged} differ from free); {nmark} support-restricted moments plus {npos} positive shifted-mark prices; {nbudget} resummed-cost guards, {nshift} constant-row positive-shift guards; volume-nonuniform global product-density control.')
