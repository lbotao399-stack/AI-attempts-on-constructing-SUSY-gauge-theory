#!/usr/bin/env python3
"""Independent exact finite checks for R117 signed moment-balanced charts.
No continuum, uniform physical spectrum or Poisson theorem is formalized here."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, permutations
from random import Random
from math import prod
import sympy as S

# Exact combinatorics: all exceptional pure-P multiindices, and the special
# all-ones fourth moment under proper signed coordinate permutations.
counts={}
for d in (2,3):
    exceptional={a for a in product(range(d+1),repeat=4)
                 if all(sum(a)-a[i]<=d for i in range(4))}
    expected={a for a in product(range(d+1),repeat=4) if sum(a)<=d}
    if d==3: expected.add((1,1,1,1))
    assert exceptional==expected
    counts[d]=len(exceptional)
def perm_sign(p): return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
fixture={}
for p in permutations(range(4)):
    for signs in product((-1,1),repeat=4):
        x=tuple(signs[j]*(p[j]+1) for j in range(4))
        fixture[x]=F(perm_sign(p)*prod(signs),384)
assert len(fixture)==384
# This signed array is proper invariant but not invariant under a single
# improper reflection, so it tests the quarter-turn without full Pin.
def quarter(x):return (x[1],-x[0],x[2],x[3])
def single_reflect(x):return (-x[0],x[1],x[2],x[3])
for x,f in fixture.items():
    assert fixture[quarter(x)]==f
    assert fixture[single_reflect(x)]==-f
assert sum(f*prod(x) for x,f in fixture.items())==0

# Construct independent signed exact lattice duals with finite away-from-zero
# support and rational nonuniform positive base weights. Not continuous bump.
b=4; nodes=(-3,-1,1,3); base={-3:F(1,5),-1:F(2,7),1:F(2,7),3:F(1,5)}
d=3
H=S.Matrix([[sum(base[x]*F(x,b)**(i+j) for x in nodes)
               for j in range(d+1)] for i in range(d+1)])
Hi=H.inv()
eta=[{x:base[x]*sum(F(Hi[s,r])*F(x,b)**s for s in range(d+1))
      for x in nodes} for r in range(d+1)]
dual_checks=0
for q,r in product(range(d+1),repeat=2):
    assert sum(F(x,b)**q*w for x,w in eta[r].items())==int(q==r)
    dual_checks+=1
    assert all(eta[r][-x]==(-1)**r*eta[r][x] for x in nodes)
def clean(data):return {x:v for x,v in data.items() if v}
def plus(dest,data,scale=1):
    for x,v in data.items():dest[x]+=scale*v
def moment(data,alpha):
    return sum(v*prod(F(x_j,b)**k for x_j,k in zip(x,alpha)) for x,v in data.items())
def project(data,j,r):
    marg=defaultdict(F)
    for x,v in data.items():
        z=x[:j]+x[j+1:]
        marg[z]+=v*F(x[j],b)**r
    return clean({z[:j]+(u,)+z[j:]:v*w for z,v in marg.items() if v
                   for u,w in eta[r].items() if w})
def alternatives(data,j):
    out=[project(data,j,r) for r in range(d+1)]
    rem=defaultdict(F,data)
    for o in out:plus(rem,o,-1)
    return [clean(rem)]+out  # label -1=Q; 0..3=P
# Nontrivial signed radial shell: axial and diagonal points at same radius 2.
shell={}
for j in range(4):
    for s in (-1,1):
        x=[0]*4;x[j]=s*2;shell[tuple(x)]=F(1,8)
for x in product((-1,1),repeat=4):shell[x]=-F(1,16)
for a in product(range(4),repeat=4):
    if sum(a)<=3 or a==(1,1,1,1):assert moment(shell,a)==0
assert moment(shell,(4,0,0,0))!=0
# Include deliberately nonzero leakage by adding a point; confirms that the
# balancing does not silently lose exceptional coefficients.
shell[(2,0,0,0)]+=F(1,7)
charts=[{} for _ in range(4)]
for x,v in shell.items():
    n=sum(t*t for t in x)
    for j in range(4):
        if x[j]: charts[j][x]=v*F(x[j]**2,n)

out=[defaultdict(F) for _ in range(4)]
leak=defaultdict(F)
route_counts=defaultdict(int)
def route(origin,labels,term):
    if not term:return
    qs=[i for i,k in enumerate(labels) if k==-1]
    if any(i!=origin for i in qs):
        j=origin;route_counts['transverse_Q']+=1
    elif qs:
        j=next(i for i in range(4) if i!=origin)
        route_counts['move_clock_Q']+=1
    else:
        eligible=[i for i in range(4) if sum(labels)-labels[i]>d]
        if not eligible:
            plus(leak,term);route_counts['exceptional']+=1
            return
        j=eligible[0];route_counts['pure_P']+=1
    assert all(x[j]!=0 and all(abs(a)<8 for a in x) for x in term)
    plus(out[j],term)
def expand(origin,j,labels,term):
    if not term:return
    if j==4: route(origin,labels,term);return
    for r,o in zip(range(-1,d+1),alternatives(term,j)):
        expand(origin,j+1,labels+(r,),o)
for j,chart in enumerate(charts):expand(j,0,(),chart)
# Reconstruct leakage independently from each exact global moment.
expected=defaultdict(F)
for a in product(range(4),repeat=4):
    if all(sum(a)-a[i]<=d for i in range(4)):
        m=moment(shell,a)
        for x in product(nodes,repeat=4):
            expected[x]+=m*prod(eta[r][u] for r,u in zip(a,x))
assert clean(leak)==clean(expected)
full=defaultdict(F,leak)
for data in out:plus(full,data)
assert clean(full)==clean(shell)
momchecks=0
for i,data in enumerate(out):
    times={x[i] for x in data}
    for a in product(range(4),repeat=3):
        if sum(a)>d:continue
        by_time=defaultdict(F)
        for x,v in clean(data).items():
            z=x[:i]+x[i+1:]
            assert x[i]!=0
            by_time[x[i]]+=v*prod(F(x_j,b)**k for x_j,k in zip(z,a))
        assert all(v==0 for v in by_time.values())
        momchecks+=len(times)

# Original R101 paired arc positivity and decreasing clock. Static pairs
# q=1 are counted once, not with duplicate return.
arc_checks=0
for N in (4,6,8,10,12,16):
    for q in (F(0),F(1,4),F(1,2),F(3,4),F(9,10),F(1)):
        # q=0 is a closure check only; actual transfer q>0.
        arc=lambda t: (q**t+q**(N-t)) if q<1 else F(1)
        total=sum(arc(t) for t in range(N))
        for t in range(N//2+1):
            assert (t+1)*arc(t)<=total
            if t<N//2:assert arc(t)>=arc(t+1)
            arc_checks+=1
# Exact real cosine+sine translation normalization on Z_4^3; integers
# are exact here because every phase is in {1,i,-1,-i}.
modes=list(product(range(4),repeat=3)); V=len(modes)
trans_checks=0
def phase(x,k): return (1,1j,-1,-1j)[sum(u*v for u,v in zip(x,k))%4]
for k in modes:
    for q in modes:
        u=sum(phase(x,k).real*phase(x,q) for x in modes)
        v=sum(phase(x,k).imag*phase(x,q) for x in modes)
        def norm(z):return int(z.real)**2+int(z.imag)**2
        delta=int(q==k)+int(q==tuple(-p%4 for p in k))
        assert 2*(norm(u)+norm(v))==V*V*delta
        trans_checks+=1
# Count lattice cube points, including empty sub-grid case (frequency 2pi/N
# divided out symbolically). In dimension 3, count excludes zero.
grid_checks=0
for N in (8,16,32,64):
    for r in (F(1,4),F(1,2),F(1),F(5,4),F(2),F(15,4)):
        vals=range(-N//2,N//2)
        count=sum(1 for x in product(vals,repeat=3) if x!=(0,0,0) and max(map(abs,x))<=r)
        assert (count==0 if r<1 else count<=27*r**3)
        grid_checks+=1
# Symbolic exponent check independently using exact rational powers.
eps=F(1,100)
# a^-2 (ab)^4 b^3 (bK)^(d+1) K^3 = a^2 b^(8+d) K^(d+4)
for degree in (2,3):
    K_a=-F(2,degree+4)+eps
    K_b=-F(degree+8,degree+4)
    assert 2+(degree+4)*K_a==(degree+4)*eps
    assert degree+8+(degree+4)*K_b==0
    assert K_a-F(1,2)*(1+K_b)==eps
    assert K_a-K_b==F(degree+6,degree+4)+eps

# Charge-preserving proper quarter-turn check in a literal Clifford
# representation (independent of transfer/momentum estimate).
I=S.I;eye=S.eye(2)
x=S.Matrix([[0,1],[1,0]]);y=S.Matrix([[0,-I],[I,0]]);z=S.diag(1,-1)
g=[S.kronecker_product(x,eye),S.kronecker_product(y,eye),
   S.kronecker_product(z,x),S.kronecker_product(z,y)]
C=g[0]*g[2]
U=(S.eye(4)+g[0]*g[1])/S.sqrt(2)
def eq(a,b):assert (a-b).applyfunc(S.simplify)==S.zeros(a.rows,a.cols)
eq(U.T*C*U,C);assert S.simplify(U.det())==1
eq(U.inv()*g[0]*U,g[1]);eq(U.inv()*g[1]*U,-g[0])
eq(U.inv()*g[2]*U,g[2]);eq(U.inv()*g[3]*U,g[3])
print(f"PASS exceptional counts {counts}; proper-but-not-full signed fixture {len(fixture)}; "
      f"{dual_checks} exact dual moments; {dict(route_counts)} routed branches; "
      f"{momchecks} exact transverse moments; {arc_checks} paired-arc cap checks; "
      f"{trans_checks} cosine/sine normalization checks; {grid_checks} mode counts; "
      "both exponents and literal charge-preserving quarter-turn. Finite algebra only.")

# Independent Ward degree-zero test directly on the even periodic torus.
# Deliberately choose arbitrary rational wrapped coefficients and no smooth
# global coordinate, as actual Ward zero mean uses only permutation IBP.
rng=Random(117511); N=8; reps=tuple(range(-N//2,N//2))
grid=tuple(product(reps,repeat=4)); R=2
def shift(x,i,s):
    y=list(x);y[i]=(y[i]+s+N//2)%N-N//2;return tuple(y)
base={x:F(rng.randint(-19,19),13) if max(map(abs,x))>R else F(0) for x in grid}
# Two unequal signed bump weights, neither zero-time nor a seam.
eta0={-1:F(1,3),1:F(2,3)}
def p0(data,j):
    marg=defaultdict(F)
    for x,v in data.items():marg[x[:j]+x[j+1:]]+=v
    return clean({z[:j]+(t,)+z[j:]:v*w for z,v in marg.items() if v
                  for t,w in eta0.items()})
def l1(data):return sum(abs(v) for v in data.values())
wardm=wardarc=wardseam=wardterms=0
for mu in range(4):
    f={x:(base[shift(x,mu,1)]-base[shift(x,mu,-1)])/2 for x in grid}
    f=clean(f)
    assert sum(f.values())==0 and all(max(map(abs,x))>=R for x in f)
    wardseam+=sum(any(v==-N//2 for v in x) for x in f)
    init=[{} for _ in range(4)]
    for x,v in f.items():
        # last of largest absolute coordinate as independent tie convention
        i=max(range(4),key=lambda j:(abs(x[j]),j));init[i][x]=v
    alloc=[defaultdict(F) for _ in range(4)];zero=defaultdict(F)
    def expand0(i,j,qs,data):
        global wardterms
        if not data:return
        if j==4:
            if not qs: plus(zero,data);return
            k=i if any(q!=i for q in qs) else next(k for k in range(4) if k!=i)
            assert all(abs(x[k])>=1 for x in data)
            plus(alloc[k],data);wardterms+=1;return
        p=p0(data,j); q=defaultdict(F,data);plus(q,p,-1)
        expand0(i,j+1,qs,p)
        expand0(i,j+1,qs+(j,),clean(q))
    for i,data in enumerate(init):expand0(i,0,(),data)
    assert not clean(zero)
    full=defaultdict(F)
    for data in alloc:plus(full,data)
    assert clean(full)==f and sum(l1(data) for data in alloc)<=81*l1(f)
    for i,data in enumerate(alloc):
        marg=defaultdict(F)
        for x,v in clean(data).items():marg[x[i]]+=v
        assert all(v==0 for v in marg.values())
        assert -N//2 in reps and N//2 not in reps
        wardm+=len(marg)
        for q in (F(1,5),F(1,2),F(9,10),F(1)):
            assert sum(v*q**abs(t) for t,v in marg.items())==0
            if q<1: assert sum(v*q**(N-abs(t)) for t,v in marg.items())==0
            wardarc+=1
print(f"PASS Ward periodic degree-zero: {wardterms} routed terms, {wardm} exact clock marginals, "
      f"{wardseam} nonzero seam coefficients, {wardarc} paired true thermal zero-arc fixtures; "
      "single even-torus tie representatives, exact zero total and l1<=81, no positivity assumed.")
