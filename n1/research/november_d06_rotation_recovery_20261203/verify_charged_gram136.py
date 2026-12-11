#!/usr/bin/env python3
"""Exact source pins and finite isotypic/energy-bin algebra, not a Wilson simulation.

The note charged_gram136.md derives the actual path-integral and analytic weighted
bounds. Here the finite rational fixtures challenge the normalizations, nested
Gram errors, Hilbert--Schmidt bound and negative-H cutoff.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import hashlib
import sympy as sp

here = Path(__file__).resolve().parent
root = here.parent
repo = here.parents[2]
scope = 'n1/research/november_d06_rotation_recovery_20261203/'
pins = {
 'd06_haar_balls_r74/haar_ball_wilson_graphs.md': 'be4e1b97b58210697fd03a5f1034b26dd486e17d',
 'd06_r78/compressed_gibbs_heatbath.md': '69cec95f49d52927e6a12e564e7cd27e2de68d43',
 'd06_r89/axial_transfer_dyadic_decay.md': '96e4ef7fe389879ec7360f227d3af72d4ff88517',
 'r97_research/original_electric_spin_exponential_moments.md': 'e51c0833e60f793290b59e3047ee3a8de7168916',
 'r113_research/electric_fsum_lead113.md': '1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b',
 'r115_research/electric_candidate115.md': '7fdc2384262321fa4505acdc919eee24a08baf0c',
 'r117_research/flip117.md': '2f262908c32852321d5754cd941755124641bc73',
 'r127_research/ward127.md': 'b2632951aa62365ef79267b0f9095ae3464ac8be',
 'r135_research/physical_tangent135.md': '5ce06f93e14920da28523e5bf823a72d3ac6d4fa',
 'r135_research/physical_tangent_review135.md': '0d4c02e6b0c9106f4df13688324765ca8982f3e8',
 'n1/research/continuum_20261124/all_slab_majorana_transfer.md': 'e43f6139774cd87ca54f764fa8f9705667c8726c',
 'n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md': '75324f1cb1179284b54652d2eb2dc8f16e2087a5',
 'n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md': 'c0622959cf28b586e86b71bf18abdea4ca146998',
}
def blob(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for p,h in pins.items():
    name = Path(p).name
    native = p if p.startswith('n1/') else scope + name
    candidates = [root/p,here/name,repo/native,repo.parent/'historical'/native,
                  root/'r135_leads/replay_repo'/native,root/'r136_leads/replay_repo'/native]
    assert any(c.is_file() and blob(c.read_bytes()) == h for c in candidates), (p,h)

counts=defaultdict(int)
rng=Random(136300)
# SU(2) fundamental trace x has exact normalized Haar moments:
# for x=2 cos θ, Haar sin²θ dθ, E x^(2k)=Catalan(k).
x=sp.Symbol('x')
characters=[sp.Integer(1),x]
for n in range(2,11):
    characters.append(sp.expand(x*characters[-1]-characters[-2]))
def haar(poly):
    return sum(coeff*(sp.Rational(comb(deg[0],deg[0]//2),deg[0]//2+1)
                      if deg[0]%2==0 else 0)
               for deg,coeff in sp.Poly(poly,x).terms())
for n,m in product(range(11),repeat=2):
    assert haar(characters[n]*characters[m])==int(n==m)
    counts['SU2 character orthogonality']+=1
    # On a single irrep m the central Haar integral d_n χ_n * π_m is
    # scalar d_n E χ_n χ_m / d_m. It must be full identity, not 1/d_m.
    scalar=sp.Rational(n+1,m+1)*haar(characters[n]*characters[m])
    assert scalar==int(n==m)
    counts['full isotypic normalization']+=1
for n in range(11):
    assert characters[n].subs(x,2)==n+1
    for t in [F(-2),F(-7,4),F(-1),F(0),F(3,4),F(7,4),F(2)]:
        assert abs(characters[n].subs(x,t))<=n+1
        counts['bounded character guard']+=1
# SU(2) normalized e^(sJ_z) multiplier from continued weight character,
# do not interpret these finite rational values as a proof of kernel convergence.
for n in range(11):
    for a in [F(1),F(5,4),F(3,2),F(2)]:
        value=characters[n].subs(x,a+1/a)/(n+1)
        assert value==sum(a**(n-2*k) for k in range(n+1))/(n+1)
        assert value>=1
        assert (4*value)**2>=a**n
        high=sum(1 for k in range(n+1) if 2*(n-2*k)>=n)
        assert 4*high>=n+1
        counts['electric character weights']+=1
# periodic winding private-pivot selection and omission of at most two spectator links
for N in [32,64,97,111,173,301]:
    for ell in [2,3,5,9]:
        stride=ell+2
        pivots=[j*stride for j in range(N//stride)]
        assert len(pivots)>=2
        for a in pivots:
            for b in pivots:
                if a==b: continue
                endpoints=lambda v:(v,(v+1)%N)
                ds=[min((u-v)%N,(v-u)%N) for u in endpoints(a) for v in endpoints(b)]
                assert min(ds)>=ell
                counts['periodic endpoint separation']+=1
        for y,z in [(0,1),(N-1,0),(pivots[0],pivots[-1])]:
            rest=[p for p in pivots if p not in {y,z}]
            assert len(rest)>=len(pivots)-2
            counts['spectator pivot omission']+=1

def qrat():
    return F(rng.randrange(-4,5),rng.choice([1,2,3,5,7]))
def dmat(vals):
    return sp.diag(*[sp.Rational(v) for v in vals])
def hs2(M):
    return sum(t*t for t in M)
def vec2(v):
    return sum(t*t for t in v)
# Generic finite O fixtures deliberately include positive/negative cutoff
# thresholds H via a rational t=e^H; no physical eigenvalue claim.
for fixture in range(12):
    bq=rng.choice([F(1,2),F(2,3),F(3,4),F(4,5)])
    N=rng.choice([2,3,4,5,7,9])
    physical=[rng.choice([F(1),F(7,8),F(3,4),F(2,3)])*bq**rng.randrange(7) for _ in range(5)]
    charged=[rng.choice([F(1),F(7,8),F(3,4),F(2,3)])*bq**rng.randrange(7) for _ in range(6)]
    top=max(physical+charged)
    O=sp.Matrix(6,5,lambda i,j:sp.Rational(qrat()))
    OO=O*O.T
    Z=sum(a**N for a in physical)
    pm=[a**N/Z for a in physical]
    chmom=sum(a**N/Z*vec2(OO[:,m]) for m,a in enumerate(charged))
    bins=[]
    for a in physical:
        b=0
        while a<=top*bq**(b+1):
            b+=1
        bins.append(b)
        assert top*bq**(b+1)<a<=top*bq**b
        counts['actual bin membership']+=1
    for t in [F(1,3),F(2,3),F(1),F(3,2),F(3)]:
        maxb=max(bins)
        piv=[]
        for b in range(maxb+1):
            rb=top*bq**b
            sel=[int(a>t*rb) for a in charged]
            piv.append(dmat(sel))
            Ab=O.T*piv[b]*O
            assert hs2(Ab)<=sum(vec2(OO[:,m]) for m,v in enumerate(sel) if v)
            counts['finite HS Bessel']+=1
            for m,v in enumerate(sel):
                if not v:
                    assert charged[m]*bq<=t*rb*bq
        input_cost=sum(pm[i]*vec2(O.T*piv[bins[i]]*O[:,i]) for i in range(len(physical)))
        bin_cost=sum((top*bq**b)**N/Z*hs2(O.T*piv[b]*O) for b in range(maxb+1))
        geometric=sum(vec2(OO[:,m])/Z*sum((top*bq**b)**N for b in range(maxb+1)
                        if a>t*top*bq**b) for m,a in enumerate(charged))
        bound=t**(-N)*chmom/(1-bq**N)
        assert input_cost<=bin_cost<=geometric<=bound
        counts['energy bin weighted bound']+=1
        for m,a in enumerate(charged):
            s=sum((top*bq**b)**N for b in range(maxb+1) if a>t*top*bq**b)
            assert s<=t**(-N)*a**N/(1-bq**N)
            counts['geometric tail per actual m']+=1
        V=sp.Matrix.hstack(*[(sp.eye(6)-piv[b])*O[:,i] for i,b in enumerate(bins)])
        Delta=O.T*O-V.T*V
        for i,j in product(range(len(physical)),repeat=2):
            if physical[i]>physical[j]:
                # nested Gram error with charged projection chosen by j
                assert bins[i]<=bins[j]
                assert Delta[j,i]==(O.T*piv[bins[j]]*O)[j,i]
                counts['nested Gram identity']+=1
        # For external ratio <=R, actual p_i <=R^N p_j before Bessel.
        for R in [F(1),F(5,4),F(3,2),F(3),F(50)]:
            strict_cost=sum(pm[i]*Delta[j,i]**2 for i,j in product(range(len(physical)),repeat=2)
                  if physical[j]<physical[i]<=R*physical[j])
            assert strict_cost<=R**N*input_cost<=R**N*bound
            counts['external weight and cutoff budget']+=1
        # Gram positive after nested cuts, not a positive error matrix.
        for k in range(3):
            a=sp.Matrix([sp.Rational(qrat()) for _ in physical])
            assert (a.T*V.T*V*a)[0]==vec2(V*a)>=0
            counts['retained PSD']+=1
# Charge mass suppression can support a cutoff multiplier below one.
# Synthetic rational normalized budget factors, exact strict cost algebra.
for N,M,a in product([2,5,9,13], [F(1),F(3,2),F(2)], [F(1,4),F(1,2),F(3,4)]):
    threshold=M*a # H=H_ext+log a; when M small enough this is <1
    charge=a**(2*N)
    assert charge*(M/threshold)**N==a**N
    assert a**N<=1
    counts['negative-H charged suppression']+=1

# Quarter-circle propagation, finite exact Schatten/Cauchy tests:
# choose N divisible by 4 so all matrix roots here are rational powers.
for fixture in range(16):
    N=rng.choice([4,8,12])
    t=N//4
    physical=[F(rng.randrange(1,9),8) for _ in range(4)]
    charged=[F(rng.randrange(1,9),8) for _ in range(5)]
    O=sp.Matrix(5,4,lambda i,j:sp.Rational(qrat()))
    Z=sum(a**N for a in physical)
    Lp=dmat([a**t for a in physical])
    Lc=dmat([a**t for a in charged])
    A=O.T*Lc
    B=O*Lp
    # ||A||_4^4, ||B||_4^4 exactly via Bessel and AM-GM
    Ac4=hs2(A.T*A)
    Bn4=hs2(B.T*B)
    Mc=sum(a**N/Z*vec2((O*O.T)[:,m]) for m,a in enumerate(charged))
    Mn=sum(a**N/Z*vec2((O.T*O)[:,i]) for i,a in enumerate(physical))
    assert Ac4<=Z*Mc and Bn4<=Z*Mn
    counts['quartic moments']+=2
    AB2=hs2(A*B)
    assert AB2**2<=Ac4*Bn4<=Z**2*Mc*Mn
    counts['Schatten Holder']+=1
    M=O.T*Lc*O
    oriented=sum(physical[i]**(N-2*t)/Z*M[j,i]**2
              for i,j in product(range(len(physical)),repeat=2))
    assert oriented==AB2/Z
    for R in [F(1),F(5,4),F(2),F(9)]:
        # squared normalization uses no half-power; fixed upper relative h
        strict=sum(physical[i]**(N-t)*physical[j]**(-t)/Z*M[j,i]**2
                  for i,j in product(range(len(physical)),repeat=2)
                  if physical[j]<physical[i]<=R*physical[j])
        assert strict<=R**t*oriented
        assert strict**2 <= R**(2*t)*Mc*Mn
        counts['propagated pair budget']+=1

print(f'{len(pins)} immutable native blob pins; '+ '; '.join(f'{v} {k}' for k,v in counts.items()))
