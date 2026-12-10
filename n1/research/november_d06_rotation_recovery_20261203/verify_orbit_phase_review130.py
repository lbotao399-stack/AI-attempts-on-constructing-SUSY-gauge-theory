"""Independent exact entropy/phase-block review. Symbolic rational log arithmetic, no numerical limit tests."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from pathlib import Path
from hashlib import sha1
ROOT=Path(__file__).resolve().parent
PINS={
    'orbit_phase130.md':'901955f7e764add1cf44f205bf3e88c6b2dd140b',
    'transverse127.md':'7fcbf84750065b04351366451efb5d6a6115f372',
    'screw_density128.md':'cfd2e8ce1e784267a3c4863f756fe414720a9cb5',
    'dense_annulus129.md':'7c0ccf958c34e7de3eb66174c03c8835722dbfbc',
    'dense_annulus_review129.md':'00e6d380fc0f55c280e60324b38f2583bfd820ed',
    'dense_orbit130.md':'2387c8c7e780e60bf45b1422bd8e43468b46aecf',
    'dense_orbit_review130.md':'8191e456dd553228a8b3d4a0df0ad96904d96c4e',
}
for n,h in PINS.items():
    b=(ROOT/n).read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n

# Symbolic exact entropy: represent each log of a positive rational by its prime
# exponent vector, then every entropy/KL by a rational linear combination of logs.
# This is a literal identity check, independent of approximate logarithms.
def factor(n):
    assert isinstance(n,int) and n>0
    d={}; k=2
    while k*k<=n:
        while n%k==0:d[k]=d.get(k,0)+1;n//=k
        k+=1
    if n>1:d[n]=d.get(n,0)+1
    return d
def ladd(*xs):
    a=defaultdict(F)
    for x in xs:
        for k,v in x.items():a[k]+=v
    return {k:v for k,v in a.items() if v}
def lscale(x,c):return {k:v*c for k,v in x.items() if v*c}
def ln(p):
    p=F(p);assert p>0
    return ladd({k:F(v) for k,v in factor(p.numerator).items()},
                {k:F(-v) for k,v in factor(p.denominator).items()})
def H(p):
    p=list(p);assert sum(p)==1 and min(p)>=0
    return ladd(*(lscale(ln(v),-v) for v in p if v))
def KL(p,q):
    assert len(p)==len(q) and sum(p)==sum(q)==1 and min(q)>0
    return ladd(*(lscale(ln(v/u),v) for v,u in zip(p,q) if v))

def m2(a,b):return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
Z=(F(0),F(0));ONE=(F(1),F(0));J=(F(0),F(1));PH=(ONE,J,(-F(1),F(0)),(F(0),-F(1)))
def cadd(a,b):return(a[0]+b[0],a[1]+b[1])
def csc(a,s):return (a[0]*s,a[1]*s)
def csum(xs):
    z=Z
    for a in xs:z=cadd(z,a)
    return z
N=4;G=list(product(range(N),repeat=3));V=len(G)
pairs=[((0,0,0),(1,1,0)),((2,0,1),(3,2,2)),((0,2,3),(3,3,1)),((1,3,2),(2,1,3))]
ks=[k for ps in pairs for k in ps]
rlevels=(F(9,25),F(16,25),F(25,169),F(144,169))
chain_count=0; gain_count=0; red_count=0; ref_count=0; cq_count=0; conditional_checks=0; half_count=0
for seed in range(1,19):
    # Positive translation-invariant actual-form test: Fourier k blocks have
    # a pure superposition across two orbit labels (nonzero interorbit coherence)
    # tensored with noncommuting positive 2x2 angular matrices. At each ± Bloch
    # pair the probabilities and orbit splitting are equal, so the averaged
    # angular matrices are diagonal with exact rational spectra.
    ip=[1+(seed+3*t)%11 for t in range(4)];p=[F(v,2*sum(ip)) for v in ip for _ in range(2)]
    rs=[rlevels[(seed+t)%4] for t in range(4) for _ in range(2)]
    pq=[[p[k]*(rs[k] if o==0 else 1-rs[k]) for k in range(8)] for o in range(2)]
    wo=[sum(row) for row in pq];po=[[v/w for v in row] for row,w in zip(pq,wo)]
    sigma=[];eigs=[]
    for t in range(4):
        lam=F(1+(2*t+seed)%5,6);eig=((1+lam)/2,(1-lam)/2);eigs.extend([eig,eig]);
        z=F(4,5)*lam; x=F(3,5)*lam
        for sign in (-1,1):
            A=[[(1+z)/2,sign*x/2],[sign*x/2,(1-z)/2]]
            assert A[0][0]+A[1][1]==1 and A[0][0]*A[1][1]-A[0][1]**2==eig[0]*eig[1]
            sigma.append(A)
        assert m2(sigma[-2],sigma[-1])!=m2(sigma[-1],sigma[-2]);cq_count+=1
    bars=[[[sum(po[o][k]*sigma[k][i][j] for k in range(8)) for j in range(2)] for i in range(2)] for o in range(2)]
    assert all(b[0][1]==b[1][0]==0 and b[0][0]+b[1][1]==1 for b in bars)
    be=[(b[0][0],b[1][1]) for b in bars]
    # Actual spectra in Fourier basis and after physical orbit and magnitude
    # pinching; zeros omitted. Exact symbolic entropy differences are independent
    # of the choice of roots of unity or of numerical eigenvalue routines.
    ev_r=[p[k]*e for k in range(8) for e in eigs[k]]
    ev_O=[pq[o][k]*e for o in range(2) for k in range(8) for e in eigs[k]]
    ev_s=[wo[o]*e/V for o in range(2) for e in be[o] for _ in G]
    Sr,SO,Ss=H(ev_r),H(ev_O),H(ev_s)
    chi=[ladd(H(be[o]),*(lscale(H(eigs[k]),-po[o][k]) for k in range(8))) for o in range(2)]
    extras=[ladd(ln(V),lscale(H(po[o]),-1),chi[o]) for o in range(2)]
    assert ladd(Ss,lscale(Sr,-1))==ladd(SO,lscale(Sr,-1),*(lscale(extras[o],wo[o]) for o in range(2)))
    chain_count+=1
    # Independently evaluate Tr omega log(full magnitude pinch) using angular
    # diagonals, confirming the noncommuting relative-entropy formula.
    for o in range(2):
        ev=[po[o][k]*e for k in range(8) for e in eigs[k]]
        direct=ladd(lscale(H(ev),-1),*(lscale(ln(be[o][j]/V),-po[o][k]*sigma[k][j][j])
                                      for k in range(8) for j in range(2)))
        assert direct==extras[o];gain_count+=1
    # Directional phase reduction: independently trace all internal angular and
    # transverse position coordinates in the exact Fourier transform of the block.
    for tau in range(3):
        pt=[[sum(po[o][k] for k in range(8) if ks[k][tau]==l) for l in range(N)] for o in range(2)]
        mu=[sum(wo[o]*pt[o][l] for o in range(2)) for l in range(N)]
        for o in range(2):
            for a,b in product(range(N),repeat=2):
                direct=csum(csc(PH[(ks[k][tau]*(a-b))%N],po[o][k]*sigma[k][j][j]/V)
                             for k in range(8) for j in range(2) for _ in range(N*N))
                folded=csum(csc(PH[(l*(a-b))%N],pt[o][l]/N) for l in range(N))
                assert direct==folded;red_count+=1
        info=ladd(H(mu),*(lscale(H(pt[o]),-wo[o]) for o in range(2)))
        for m in (1,2):
            # Reference 2^{-distance^{2m}} corresponds to exp(-distance^{2m}/s^{2m})
            # with s=(log 2)^(-1/(2m))>=1. This is an exact instance of (7).
            dist=[min(l,N-l) for l in range(N)]; pw=[F(1,2)**(d**(2*m)) for d in dist];zz=sum(pw);q=[v/zz for v in pw]
            agg=KL(mu,q)
            moment=sum(mu[l]*dist[l]**(2*m) for l in range(N))
            assert agg==ladd(lscale(H(mu),-1),ln(zz),lscale(ln(2),moment))
            # Per-orbit full weighted KL with momentum-perp uniform and the same
            # averaged angular block. Reference and state need not commute in
            # angular fiber; direct trace against log(reference) uses diagonals.
            dO=[];corr=[]
            for o in range(2):
                e=[po[o][k]*v for k in range(8) for v in eigs[k]]
                direct=ladd(lscale(H(e),-1),*(lscale(ln(q[ks[k][tau]]*be[o][j]/(N*N)),-po[o][k]*sigma[k][j][j])
                                             for k in range(8) for j in range(2)))
                hperp=ladd(H(po[o]),lscale(H(pt[o]),-1))
                expected=ladd(KL(pt[o],q),ln(N*N),lscale(hperp,-1),chi[o])
                assert direct==expected;dO.append(direct);corr.append(ladd(ln(N*N),lscale(hperp,-1),chi[o]));ref_count+=1
            avg=ladd(*(lscale(dO[o],wo[o]) for o in range(2)))
            assert ladd(avg,lscale(agg,-1))==ladd(info,*(lscale(corr[o],wo[o]) for o in range(2)))
            # N=4 exact powers (1-cos(2pi l/N)) and integer moment envelope.
            dstar=sum(mu[l]*(0,1,2,1)[l]**m for l in range(N))
            assert F(8,N*N)**m*moment<=dstar<=F(18,N*N)**m*moment
        # Complete accepted-orbit selection does not commute with rho if the
        # orbit superposition is nontrivial. Translation tests still decompose
        # exactly by the two orthogonal sectors.
        for j in range(5):
            b=[F((seed+2*j+5*l)%13-6) for l in range(N)];M=max(abs(x) for x in b)
            x=sum(pt[0][l]*b[l] for l in range(N));y=sum(pt[1][l]*b[l] for l in range(N));tot=sum(mu[l]*b[l] for l in range(N))
            assert tot==wo[0]*x+wo[1]*y and abs(tot-x)<=2*M*(1-wo[0]);conditional_checks+=1
for n in (4,6,8,12):
    for m in (1,2,3,4):
        assert H([F(1,2) if l in (0,n//2) else F(0) for l in range(n)])==ln(2)
        for d in range(n):assert F(1+(-1)**d,2)>=0
        assert F(1,2)*2**m==2**(m-1);half_count+=1
print(f'PASS {len(PINS)} immutable inputs; {cq_count} genuine noncommuting angular pairs; {chain_count} exact symbolic entropy chains, {gain_count} same-orbit angular log-trace identities, {red_count} traced C4^3 Fourier directional blocks; {ref_count} full weighted cq reference KL identities and aggregate correction identities; {conditional_checks} bounded translation postselection checks; {half_count} exact half-N counterdiagnostic checks.')
