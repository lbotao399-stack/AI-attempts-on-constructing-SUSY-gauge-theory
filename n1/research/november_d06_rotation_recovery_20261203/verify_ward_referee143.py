"""Independent R143 E14 radial and smeared physical-clock guards. No model data."""
from fractions import Fraction as Q
from math import factorial, comb
from pathlib import Path
from hashlib import sha1
from itertools import product, combinations

here=Path(__file__).resolve().parent
folder=Path('n1/research/november_d06_rotation_recovery_20261203')
source=Path('n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md')
pins={source:'c0622959cf28b586e86b71bf18abdea4ca146998',
      **{folder/f:h for f,h in {
          'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
          'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',
          'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
          'local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff',
          'ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a',
          'ward_locality_split142.md':'f50d2d14176a51ef8f130b0529c3809096e87ad4'}.items()}}
def digest(p):
    b=p.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
roots=[p for p in here.parents if (p/'n1').is_dir()]+list((here.parent).glob('r1*_leads/replay_repo'))
for f,d in pins.items():
    assert any((p/f).is_file() and digest(p/f)==d for p in roots),f

def moment(j):
    n=j//2
    return Q(0) if j%2 else Q(comb(2*n,n),(n+1)*4**n)
# Coefficient by coefficient: Haar integration of (3c-beta(1-c²))e^(beta c)=0.
# Thus both physical source means coincide, without numerical quadrature or weak expansion.
for j in range(40):
    assert 3*moment(j+1)/factorial(j)==(Q(0) if not j else (moment(j-1)-moment(j+1))/factorial(j-1))
# Independent local Taylor expansion at both polar coordinates: c=s(1-u).
# L_beta a=(3c a-(1-c²)(a'+beta*a))/4
# coeff(n)=(s(3+2n)a_n+[-s(n+2)-2beta]a_(n-1)+beta*a_(n-2))/4.
def polar_jet(s,b,source):
    out=[]
    for n,f in enumerate(source):
        old=out[-1] if n else 0
        older=out[-2] if n>1 else 0
        out.append((4*f+(s*(n+2)+2*b)*old-b*older)/(s*(3+2*n)))
    return out
njet=0
for s,b,m in product((-1,1),(Q(0),Q(2),Q(57,2)),(Q(0),Q(2,3),Q(9,10))):
    # m denotes one-link E c. The common self-source center is -3m/32.
    c=[Q(s),Q(-s)]+[Q(0)]*9
    v2=[Q(0),Q(2),Q(-1)]+[Q(0)]*8
    ht=[b*v/32-3*x/16+(3*m/32 if j==0 else 0) for j,(x,v) in enumerate(zip(c,v2))]
    hs=[-b*v/32+(3*m/32 if j==0 else 0) for j,v in enumerate(v2)]
    hc=[x-(m if j==0 else 0) for j,x in enumerate(c)]
    t,a,cj=(polar_jet(s,b,f) for f in (ht,hs,hc))
    assert [w-v for v,w in zip(t,a)]==[Q(1,4)]+[Q(0)]*10
    assert a==[-3*w/32+(Q(1,8) if j==0 else 0) for j,w in enumerate(cj)]
    assert t==[-3*w/32-(Q(1,8) if j==0 else 0) for j,w in enumerate(cj)]
    njet+=len(c)
# Exact Haar integration for a connected three-link radial law.
#  rho=(1+t*x*y)(1+u*y*z); at each end repeat full-generator IBP,
#  T_x=(1-x²)t*y/[3(1+txy)]; same z. The replaced endpoints share y.
nibp=0
for t,u in product((Q(-5,7),Q(-1,3),Q(1,11),Q(4,5)),repeat=2):
    # Explicit integrals before, after one, and after two endpoint replacements
    m2=moment(2); e1=1-m2
    raw=t*u*m2**3
    once=t*u*e1*m2*m2/3
    both=t*u*e1**2*m2/9
    assert raw==once==both!=0
    assert raw-2*once+both==0
    nibp+=1
assert moment(2)>0  # collision witness: at Haar both replacement marks vanish, E x²=1/4.
# Site star: 4-dimensional signed legs, two per clock. A face occurs once per
# unordered (signed leg pair on distinct axes), 2 branch edges in its anchor.
faces=[(a,b) for a,b in combinations(tuple(x for i in range(4) for x in (i+1,-i-1)),2) if abs(a)!=abs(b)]
assert len(faces)==24
nclass=[0,0,0]
for p,q in combinations(faces,2):
    common=set(p)&set(q)
    if not common:continue
    assert len(common)==1
    pt=any(abs(e)==1 for e in p);qt=any(abs(e)==1 for e in q)
    ct=Q(-1,8) if pt else Q(1,8);cq=Q(-1,8) if qt else Q(1,8)
    cpair=(ct+cq)/2 # averaging each chosen anchored edge, combine both directions
    assert cpair==({0:Q(1,8),1:Q(0),2:Q(-1,8)}[pt+qt])
    nclass[pt+qt]+=1
assert nclass==[36,48,36] and sum(nclass)==120,nclass
print(f'OK: {len(pins)} source pins, 40 exact Haar coefficient identities, {njet} endpoint Taylor coefficients, {nibp} overlapping-spectator separated IBP chains, star edge pairs MM/EM/EE={nclass}.')
# No analytical heat claim is inferred from these exact finite cyclic tests.
def uniformconv(m,k):
    a=[1]
    for _ in range(m):
        b=[0]*(len(a)+k-1)
        for i,v in enumerate(a):
            for j in range(k): b[i+j]+=v
        a=b
    return [Q(x,k**m) for x in a]
nk=0
for N,l,m,k in ((128,32,1,2),(256,64,2,2),(384,96,3,2),(384,64,2,2),(512,128,2,4),(512,128,4,2)):
    a=uniformconv(m,k);d=len(a)-1
    assert d<=l//16 and sum(a)==1
    for q in (Q(3,4),Q(N-1,N),Q(1)-Q(1,N*N),Q(1)):
        pair=lambda lag:q**lag+q**(N-lag)
        K=lambda j:(1-q**j)**2*(q**j+q**(N-3*j))
        D=sum(v*q**i for i,v in enumerate(a))*sum(v*q**(-i) for i,v in enumerate(a))
        smeared=sum(x*y*(pair(l+v-u)-2*pair(2*l+v-u)+pair(3*l+v-u))
                    for u,x in enumerate(a) for v,y in enumerate(a))
        assert 1<=D<=q**(-d) and smeared==D*K(l) and K(l)<=smeared<=8*K(l//2)
        assert min(min(j*l+v-u,N-j*l-v+u) for j in (1,2,3) for v in range(d+1) for u in range(d+1))>=l-d
        nk+=1
# Actual per-mark taper error N^-6, squared l1 ≤N³, weight W, compare to W³ N^-gamma.
for s,g in product((Q(1,2),Q(1)),(Q(1,1000),Q(17,10000),Q(9,10))):
    assert -3-s-(-3*s-g)<0
print(f'OK: {nk} cyclic forward/reverse B-spline smears with unprojected separated stencils; 6 taper budget comparisons.')
