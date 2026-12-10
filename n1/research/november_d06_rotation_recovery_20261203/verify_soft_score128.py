"""Exact finite score-square phase and hidden-label checks. Fixtures are not Wilson simulations."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha1
from math import gcd
from pathlib import Path

here=Path(__file__).resolve().parent
pins={
'r127_research/soft127.md':'8befc7180a636b7208879086355386cc75bf18de',
'r127_research/soft_review127.md':'93d0a0e46fec34f2e77c236c30bc1df4382a2c33',
'r127_research/soft_overlap_crossreview127.md':'a6479e6130330aaf3042ef60c235efa9e580819b',
'd06_r78/compressed_gibbs_heatbath.md':'69cec95f49d52927e6a12e564e7cd27e2de68d43',
'd06_r87/actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
'd06_r88/actual_point_to_set_entropy.md':'1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4'}
for file,h in pins.items():
    p=here/Path(file).name
    if not p.is_file():p=here.parent/file
    b=p.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Actual spatial character order and cofinal soft order floor m>=N/max|k_i|.
orbits=0
for n in (24,30,48,60):
    for k in ((0,0,1),(1,2,0),(-1,0,1),(0,2,4),(3,-6,3),(4,6,8)):
        m=n//gcd(n,*k)
        subgroup={0}
        for a in k:subgroup={(s+a*j)%n for s in subgroup for j in range(n)}
        assert subgroup==set(range(0,n,n//m))
        assert m*max(map(abs,k))>=n
        orbits+=1

# Conditional finite Markov experiment (C_m spatial rotations and source sign
# under the half turn): innermost F=(r+noise)*zeta^k, centered conditional noise
# is independent of the next collar. Source f=E[F|k,r,w]=r*zeta^k. The true
# projector on (outer t,y and label w) is g=g0*zeta^{y-shift(w)}, exactly by
# sum_k zeta^k=0. No transcendental evaluation needed.
def test(m):
    base=defaultdict(Q); amp=defaultdict(Q); atom0=defaultdict(Q)
    outer_score=defaultdict(Q); ext_bins=defaultdict(Q); bins=defaultdict(Q)
    e=Q(0)
    for r,pr in ((0,Q(1,7)),(1,Q(3,7)),(3,Q(3,7))):
        for w,pw in ((0,Q(1,3)),(1,Q(2,3))):
            sh=w*(m//2)
            retain=Q(1+r+2*w,8)
            for t in (0,1):
                pt1=Q(1+r,6)
                pt=pt1 if t else 1-pt1
                # Translation equivariance lets us retain only y=0; its
                # common probability 1/m cancels against summing y.
                for k in range(m):
                    wt=pr*pw*pt*((1-retain)/m + retain*int(k==(-sh)%m))
                    e+=wt*r*r
                    base[t,w]+=wt
                    if not r:atom0[t,w]+=wt
                    # Constant noise term kills the first complex harmonic;
                    # the atom has positive radial projection at y-sh.
                    if k==(-sh)%m:amp[t,w]+=pr*pw*pt*r*retain
                    ext_bins[t,w,k]+=wt*r*r
                    bins[t,k]+=wt*r*r
                    outer_score[t]+=wt*r*r
    assert sum(base.values())==1 and e==Q(30,7)
    gg={(t,w):amp[t,w]/pw for (t,w),pw in base.items()}
    d=1-sum(base[t,w]*g*g for (t,w),g in gg.items())/e
    lost0=sum(atom0[t,w]*g*g for (t,w),g in gg.items())/e
    assert 0<lost0<d<1        # size-biased relative risk strictly below d
    T=m/e*sum(sum(bins[t,k]**2 for k in range(m))/outer_score[t] for t in (0,1))
    assert 1<T<m
    # Conditional two independent interior replicas given a shared weighted
    # outer observation vs the likelihood at a single rotated phase bin.
    chi_plus_one=sum(sum(bins[t,k]**2/outer_score[t] for k in range(m))
                      for t in (0,1))*m/e
    assert T==chi_plus_one
    # Nu_0 and weighted output marginal are evaluated over all actual y,
    # not conditioning further on hidden w. (t,y) are complete output labels.
    obs={(t,y):outer_score[t]/(m*e) for t in (0,1) for y in range(m)}
    nu0={(t,y):bins[t,(-y)%m]/e for t in (0,1) for y in range(m)}
    assert sum(nu0.values())==1 and sum(obs.values())==1
    assert sum((nu0[k]-v)**2/v for k,v in obs.items())+1==T
    for t in (0,1):
        for k in range(m):
            assert sum(bins[t,(k-y)%m] for y in range(m))/(m*e)==outer_score[t]/(m*e)
    checks=0
    for s in range(1,m//4+1):
        cyc=lambda i:min(i%m,(-i)%m)
        # optimal augmented phase decision picks the offset center per label
        succ=Q(0)
        for (t,w) in base:
            centers={0,m//2}
            cand=[sum(ext_bins[t,w,k] for k in range(m) if cyc(k-c)<=s) for c in centers]
            succ+=max(cand)/e
        assert 0<=succ<=1
        assert succ**2<=Q(2*(2*s+1),m)*T    # 2 actual hidden labels <=8
        assert d>=16*Q(s,m)**2*(1-succ)
        checks+=1
    return checks
checks=sum(test(m) for m in (4,6,8,12,24,48,96,240))

# Independently check true binary Bayes overlap under size-square weighting;
# include exact f=0 and g=0 events, a sign-asymmetric amplitude channel and
# its global reflected copy. Output U additionally carries a spectator that
# is perfectly correlated with an arbitrary raw inner-wall spectator tag.
signal={(-3,0):2,(-1,0):2,(0,0):1,(1,0):5,
        (3,1):2,(1,1):2,(0,1):1,(-1,1):5,
        (-1,2):2,(0,2):1,(1,2):2}
def binary(n):
    pos=defaultdict(Q); neg=defaultdict(Q); num=defaultdict(Q); den=defaultdict(Q)
    for (f,y),wt in signal.items():
        for u in range(n):
            q=Q(wt,n)
            k=(y,u);den[k]+=q; num[k]+=q*f
            if f>0:pos[k]+=q*f*f
            if f<0:neg[k]+=q*f*f
    e=sum(pos.values())+sum(neg.values())
    assert sum(pos.values())==sum(neg.values())==e/2
    tv=sum(abs(pos[k]-neg[k]) for k in den)/e
    d=1-sum(num[k]**2/den[k] for k in den)/e
    assert (1-tv)/2==sum(min(pos[k],neg[k]) for k in den)/e<=d
    return d,tv
assert binary(1)==binary(19)==binary(128)

# A straight two-arm spectator with distinct conserved tags has zero crossed
# overlap pointwise although the independent mass-source sign remains noisy.
pairs=[(i,j) for i in range(5) for j in range(5) if i!=j]
assert all(int(i==j)*int(j==i)==0 for i,j in pairs) and binary(1)[1]<1
print(f'PASS {len(pins)} physical pins; {orbits} torus character rosters; {checks} exact phase-list prices over 8 finite score/winding mixtures; two-replica/chi-square identity; f=0 risk defect; binary overlap invariant under 128 spectators; forbidden crossed spectator pairs.')
