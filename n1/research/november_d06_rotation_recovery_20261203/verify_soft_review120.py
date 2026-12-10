"""Independent exact finite checks of R120 true mass clock-drop argument.
Finite thermal trace algebra and finite grid couplings, not a Wilson simulation.
The last example is a method boundary, not a counterexample to Wilson theory.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
from hashlib import sha1

root=Path(__file__).resolve().parent.parent
pins={'r99_research/full_mass_candidate.md':'39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d',
      'r101_research/far_transfer_candidate.md':'8eecfb431ea3751ecf95ead4514eab20d84990ac',
      'r101_research/physical_soft_cone_candidate.md':'1ad837ab2a42a257453459555c4b61eae60ca810',
      'r119_research/soft119.md':'3a74a082af6ff8942faf21d663cb0c81afe37ff7'}
for p,h in pins.items():
    d=(root/p).read_bytes(); assert sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()==h

# No transcendental root approximation: check cyclic rational symbol equality
# coefficient by coefficient at every site (thus all Matsubara labels at once).
cir=0
for N in range(4,49,2):
    for q in (F(1,3),F(4,5),F(10,11),F(99,100),F(1,100)):
        a=[q**t+q**(N-t) for t in range(N)]
        for t in range(N):
            assert (1+q*q)*a[t]-q*(a[(t-1)%N]+a[(t+1)%N])==((1-q**N)*(1-q*q) if t==0 else 0)
            cir+=1
# Exact momentum-projected thermal trace in finite 3-torus translation algebra.
# Complex edges, repeated eigenvalues + quasiperiodic central momentum offsets:
# only DIFFERENCES are periodic and matter. N=4 has rational real character.
N=4
lam=(F(1),F(1),F(2,3),F(4,7),F(1,8))
mom=((0,0,0),(1,1,0),(1,0,0),(2,0,1),(0,1,3)); n=len(lam)
Z=sum(l**N for l in lam)
A=[[F((i+j+1)**2+(i-j)**2,5) for j in range(n)] for i in range(n)]  # squared Hermitian matrix elements
def p_ij(i,j):return tuple((b-a)%N for a,b in zip(mom[i],mom[j]))
def rcos(k,t):return (1,0,-1,0)[(k*t)%4]
def trace(p,t):
    return sum((lam[i]**(N-t)*lam[j]**t*A[i][j] for i in range(n) for j in range(n) if p_ij(i,j)==p),F(0))/Z
def exact_sym(p,u):
    neg=tuple((-a)%N for a in p)
    v=F(0)
    for i,j in product(range(n),repeat=2):
        d=p_ij(i,j); mult=int(d==p)+int(d==neg)
        if not mult or lam[j]>lam[i]:continue
        q=lam[j]/lam[i]
        residue=lam[i]**N/Z*A[i][j]*mult/2
        if q==1: v+=(N if u==0 else 0)*residue
        else:
            z=2-2*rcos(u,1)
            v+=residue*(1-q**N)*(1-q*q)/((1-q)**2+q*z)
    return v
tr=0
for p in product(range(4),repeat=3):
    vals=[]; neg=tuple((-a)%N for a in p)
    contact=-F(7+sum(p),3)  # arbitrary signed time-local contact
    for u in range(3):
        raw=sum(rcos(u,t)*(trace(p,t)+trace(neg,t))/2 for t in range(N))
        assert raw==exact_sym(p,u)
        vals.append(contact+raw); tr+=1
    assert vals==sorted(vals,reverse=True)
    assert vals[0]-vals[-1]==exact_sym(p,0)-exact_sym(p,2)

# Exact signed-cube quantile coupling: no equality of sign-flipped spectra used.
# All finite marginals via partition by the exact rational breakpoints; |label| monotone.
Kvals=(0,1,2,3,5,8,13,21)
breaks=sorted({F(j,2*K+1) for K in Kvals for j in range(2*K+2)})
marg={K:defaultdict(F) for K in Kvals}; cells=0
for lo,hi in zip(breaks,breaks[1:]):
    u=(lo+hi)/2
    labels=[int((2*K+1)*u)-K for K in Kvals]
    assert list(map(abs,labels))==sorted(map(abs,labels))
    for K,k in zip(Kvals,labels):marg[K][k]+=hi-lo
    cells+=1
for K in Kvals:
    assert set(marg[K])==set(range(-K,K+1))
    assert set(marg[K].values())=={F(1,2*K+1)}

# Common four dimensional monotone symbol with a NEGATIVE baseline and varying spectral scales.
# Check strict path telescoping, arbitrary face masks, extrema over comparable directions.
@lru_cache(None)
def chi(k):
    out=-100
    for p,d in ((2,1),(33,2),(234,11),(983,27)):
        out+=F(p,d+sum(x*x for x in k))
    return out
face=0
for W in (1,2,4):
    for active in product((False,True),repeat=3):
        d=1+sum(active); axes=[[0] if not a else [W,W+1,2*W,4*W] for a in active]
        low=chi(tuple([W]*d+[0]*(4-d))); high=chi(tuple([4*W]*d+[0]*(4-d)))
        for p in product(*axes):
            dchi=chi((W,)+p)-chi((2*W,)+p)
            assert 0<=dchi<=low-high
            face+=1
# Exact dyadic saturation example for local massive Gaussian comparator: choose
# z(W)=x, z(2W)=4x-x², mass²=x. For one transverse matching tone p=W the clock
# drop = x/(3x)-x/(2x+4x-x²), stays >= 3/20 independent of W near 0.
sat=0
for k in range(2,101):
    x=F(1,k*k)
    drop=x/(3*x)-x/(2*x+4*x-x*x)
    assert F(3,20)<drop<F(1,6)
    sat+=1
print(f'PASS {len(pins)} original source pins; {cir} cyclic thermal resolvent coefficients; {tr} signed-contact, tie and oriented-transfer DFT readings; {cells} exact signed quantile cells; {face} conic corner comparisons; {sat} endpoint nonimplication fixtures.')

# Independent prospective two-divided-difference physical band supplier; exact finite
# integral cancellation and near-time remainder Taylor coefficient through degree 2.
sec=0
for q,z in product((F(1,3),F(4,5),F(10,11)),(F(1,8),F(1,20),F(1,100))):
    x0=z; x1=4*z-z*z;x2=4*x1-x1*x1
    assert x2>x1>x0>0
    r=(x1-x0)/(x2-x1)
    s=(1-q)**2/q
    v0,v1,v2=[1/(s+x) for x in (x0,x1,x2)]
    assert v0-v1-r*(v1-v2)==(x1-x0)*(x2-x0)/((s+x0)*(s+x1)*(s+x2))>0
    assert 1-(1+r)+r==0 and x0-(1+r)*x1+r*x2==0
    for j in range(2,13):
        from math import comb
        # Chebyshev T_t(1-x/2), exact rational linear and quadratic terms.
        def cheb(t,x):
            a,b=F(1),1-x/2
            for _ in range(t):a,b=b,(2-x)*b-a
            return a
        val=cheb(j,x0)-(1+r)*cheb(j,x1)+r*cheb(j,x2)
        # |T''_t| <= (t^4-t²)/3, so in the variable x derivative has 1/4 scaling;
        # standard two divided differences yield 1/2, sample checks only.
        assert abs(val)<=F(j**4-j**2,24)*(x1-x0)*(x2-x0)
        sec+=1
print('PASS',sec,'additional positive second-divided-difference and Chebyshev near-clock controls.')
