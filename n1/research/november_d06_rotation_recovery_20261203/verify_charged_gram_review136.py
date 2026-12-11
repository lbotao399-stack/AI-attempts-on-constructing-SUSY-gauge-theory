"""R136 independent exact finite controls, not a full analytic proof.
Check actual source blobs, SU(2) central adjoint character projection,
and physical-denominator geometrically binned nested Gram removal.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from pathlib import Path
from hashlib import sha1
from math import comb

here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
canonical='n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input'
pins={
    'original_electric_spin_exponential_moments.md':('e51c0833e60f793290b59e3047ee3a8de7168916','r97_research'),
    'electric_fsum_lead113.md':('1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b','r113_research'),
    'compressed_gibbs_heatbath.md':('69cec95f49d52927e6a12e564e7cd27e2de68d43','r78_research'),
    'physical_tangent135.md':('5ce06f93e14920da28523e5bf823a72d3ac6d4fa','r135_research'),
    'flip117.md':('2f262908c32852321d5754cd941755124641bc73','r117_research'),
    'electric_candidate115.md':('7fdc2384262321fa4505acdc919eee24a08baf0c','r115_research'),
    'ward127.md':('b2632951aa62365ef79267b0f9095ae3464ac8be','r127_research'),
    'haar_ball_wilson_graphs.md':('be4e1b97b58210697fd03a5f1034b26dd486e17d','d06_haar_balls_r74'),
    'source_transfer_theorem.md':('75324f1cb1179284b54652d2eb2dc8f16e2087a5','r135_leads/replay_repo/'+canonical),
}
def blob(p):
    b=p.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for n,(h,folder) in pins.items():
    paths=[here/n,here.parent/folder/n,here.parent/'r135_leads/replay_repo'/scope/n,
           here.parent/'team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input'/n]
    assert any(p.is_file() and blob(p)==h for p in paths),n

# Character polynomials chi_n(x)=U_n(x), x=Re(unit quaternion).
# Haar moments for the 3-sphere: E x^(2k)=Catalan_k/4^k; odd vanish.
def polyadd(a,b):
    n=max(len(a),len(b))
    return [sum((a[i] if i<len(a) else 0,b[i] if i<len(b) else 0)) for i in range(n)]
def polymul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,j in product(range(len(a)),range(len(b))): c[i+j]+=a[i]*b[j]
    return c
def moment(n):
    k=n//2
    return Q(0) if n%2 else Q(comb(2*k,k),(k+1)*4**k)
def integrate(a):return sum(Q(c)*moment(i) for i,c in enumerate(a))
chi=[[1],[0,2]]
for n in range(2,21):
    chi.append(polyadd(polymul([0,2],chi[-1]),[-c for c in chi[-2]]))
assert chi[2]==[-1,0,4]
cntchar=0
for m,n in product(range(len(chi)),repeat=2):
    assert integrate(polymul(chi[m],chi[n]))==(m==n)
    cntchar+=1
# Central d chi_2 projector has scalar integral 3 delta/(n+1), i.e. 1 on n=2.
for n in range(len(chi)):
    assert 3*integrate(polymul(chi[2],chi[n]))/(n+1)==(n==2)
# At least 1/4 of weights lie in m>=j/2, for actual spin j=n/2.
cntweight=0
for n in range(401):
    j=Q(n,2)
    count=sum(j-k>=j/2 for k in range(n+1))
    assert 4*count>=n+1
    cntweight+=1

# Matrix tests use exact physical and charged eigenvalue spectra with arbitrary O.
# q=(1+1/N), unlike analytic exp(1/N), is exact rational test of a geometric bin.
# No approximation is made to the actual native transfer; these are finite identities.
def gram(O,rows):
    n=len(O[0]);return [[sum(O[k][i]*O[k][j] for k in rows) for j in range(n)] for i in range(n)]
def rowgram(O):
    n=len(O[0]);m=len(O)
    return [[sum(O[k][i]*O[l][i] for i in range(n)) for l in range(m)] for k in range(m)]
def sqnorm(v):return sum(a*a for a in v)
def hs2(A):return sum(sqnorm(row) for row in A)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
rng=Random(136)
cntbin=cntpair=cntpsd=cntgeom=0
for trial in range(96):
    N=2+rng.randrange(2,8); n,m=5,7
    q=Q(N+1,N)
    bin_i=[rng.randrange(-9,5) for _ in range(n)]
    # lambda_i in (q^(b-1), q^b], including exact ties and endpoints
    l=[q**b*(Q(1) if rng.randrange(2) else (1+1/q)/2) for b in bin_i]
    for b,u in zip(bin_i,l):assert q**(b-1)<u<=q**b
    L=[q**rng.randrange(-12,12)*(Q(1) if rng.randrange(2) else (1+1/q)/2) for _ in range(m)]
    O=[[Q(rng.randrange(-6,7),rng.randrange(1,6)) for i in range(n)] for k in range(m)]
    cut=q**rng.randrange(-5,5)
    ext=q**rng.randrange(1,6)
    Z=sum(u**N for u in l); p=[u**N/Z for u in l]
    bins=sorted(set(bin_i))
    masks={b:{k for k,v in enumerate(L) if v>cut*q**b} for b in bins}
    E={b:gram(O,masks[b]) for b in bins}
    OO=rowgram(O); C=[sqnorm(row) for row in OO]
    sr=Q(0);sb=Q(0)
    # Bound true weighted marked bin-column sum by charged HS rows.
    for b in bins:
        r=q**b; B=[i for i,u in enumerate(bin_i) if u==b]
        s=sum(p[i]*sum(E[b][j][i]**2 for j in range(n)) for i in B)
        h=hs2(E[b]);c=sum(C[k] for k in masks[b])
        assert h<=c
        assert s<=r**N*h/Z
        sr+=s;sb+=r**N*c/Z;cntbin+=1
    # Summation across all occupied bins at fixed internal charged eigenvalue.
    constant=1/(1-q**(-N))
    S=constant*sum(L[k]**N*C[k] for k in range(m))/(Z*cut**N)
    for k in range(m):
        geometric=sum((q**b)**N for b in bins if k in masks[b])
        assert geometric<=constant*(L[k]/cut)**N
        cntgeom+=1
    assert sr<=sb<=S
    v=[[O[k][i] if k not in masks[bin_i[i]] else Q(0) for k in range(m)] for i in range(n)]
    full=gram(O,range(m))
    chopped=[[dot(v[i],v[j]) for j in range(n)] for i in range(n)]
    strict=Q(0)
    for i,j in product(range(n),repeat=2):
        if l[i]>l[j]:
            assert masks[bin_i[i]]<=masks[bin_i[j]]
            err=full[j][i]-chopped[j][i]
            assert err==E[bin_i[j]][j][i]
            if l[i]<=ext*l[j]:
                assert p[i]<=ext**N*p[j]
                strict+=p[i]*err**2
            cntpair+=1
    assert strict<=ext**N*sr<=ext**N*S
    for repeat in range(12):
        a=[Q(rng.randrange(-7,8),5) for _ in range(n)]
        quad=sum(a[i]*chopped[i][j]*a[j] for i,j in product(range(n),repeat=2))
        assert quad==sum(sum(a[i]*v[i][k] for i in range(n))**2 for k in range(m))>=0
        cntpsd+=1
# Actual periodic temporal winding geometry, including last-first cut gap.
cntwind=0
for N in range(5,102):
    for r in range(1,min(18,N)):
        J=N//(r+1)
        starts=[j*(r+1) for j in range(J)]
        endpoint=lambda t:(t%N,(t+1)%N)
        cd=lambda a,b:min(abs(a-b),N-abs(a-b))
        assert len({t for s in starts for t in endpoint(s)})==2*J
        for i in range(J):
            for j in range(i):
                assert min(cd(a,b) for a in endpoint(starts[i]) for b in endpoint(starts[j]))>=r
        cntwind+=1
# Cauchy-Schwarz on positive charged spectral spin measure, physical normalization.
# Tests exact square inequality with arbitrary nonnormalized weights, not new measure.
cntcs=0
for trial in range(96):
    w=[Q(rng.randrange(0,20),rng.randrange(1,30)) for _ in range(7)]
    x=[Q(rng.randrange(0,30),rng.randrange(1,10)) for _ in range(7)]
    assert sum(a*b for a,b in zip(w,x))**2<=sum(w)*sum(a*b*b for a,b in zip(w,x))
    cntcs+=1
print(f'R136 charged Gram independent checks: {len(pins)} immutable source pins; {cntchar} SU(2) character orthogonality pairs + {len(chi)} central projector controls; {cntweight} spin weight guards; {cntbin} weighted HS bins, {cntgeom} internal geometric sums, {cntpair} nested strict pair identities, {cntpsd} exact PSD quadratic checks; {cntwind} cyclic winding pivot rosters; {cntcs} nonnormalized positive spin Cauchy-Schwarz checks.')

# Independent exact quarter-circle propagation check: N=4t with integer t
# for rational power arithmetic. The proof allows positive noninteger t.
# These rectangular Gram fixtures use the physical external denominator only.
cntquartic=cntschatten=cntweighted=0
for trial in range(96):
    t=1+rng.randrange(3); N=4*t; n,m=4,6
    l=[Q(rng.randrange(1,13),rng.randrange(1,9)) for _ in range(n)]
    L=[Q(rng.randrange(1,10),rng.randrange(1,11)) for _ in range(m)]
    O=[[Q(rng.randrange(-6,7),rng.randrange(1,8)) for i in range(n)] for k in range(m)]
    Z=sum(u**N for u in l)
    OO=rowgram(O); O2=gram(O,range(m))
    qa=sum((L[k]*L[h])**(2*t)*OO[k][h]**2 for k,h in product(range(m),repeat=2))
    qb=sum((l[i]*l[j])**(2*t)*O2[i][j]**2 for i,j in product(range(n),repeat=2))
    assert qa<=sum(L[k]**N*sqnorm(OO[k]) for k in range(m))
    assert qb<=sum(l[i]**N*sqnorm(O2[i]) for i in range(n))
    cntquartic+=2
    prop=[[sum(O[k][i]*L[k]**t*O[k][j] for k in range(m)) for j in range(n)] for i in range(n)]
    hs=sum(l[i]**(2*t)*prop[i][j]**2 for i,j in product(range(n),repeat=2))
    assert hs**2<=qa*qb
    cntschatten+=1
    ext=Q(1+rng.randrange(1,8),2)
    total=Q(0)
    for i,j in product(range(n),repeat=2):
        if l[j]<l[i]<=ext*l[j]:
            lhs=l[i]**N/Z*prop[i][j]**2/(l[i]*l[j])**t
            rhs=ext**t*l[i]**(2*t)/Z*prop[i][j]**2
            assert lhs<=rhs
            total+=lhs
            cntweighted+=1
    assert total<=ext**t*hs/Z
print(f'R136 propagated charged Gram checks: {cntquartic} exact AM-GM quartic controls; {cntschatten} squared Schatten HS controls; {cntweighted} normalized strict-band pair inequalities.')
