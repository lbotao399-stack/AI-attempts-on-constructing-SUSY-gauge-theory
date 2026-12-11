"""Independent R145 actual-source, cyclic-root, native-arc and killed-wall regression.
Only exact rational or finite-field arithmetic. The 4D analytic claims need the proof.
Run inside the research packet or with the R144 native replay tree nearby."""
from fractions import Fraction as Q
from hashlib import sha1
from pathlib import Path
from itertools import product, combinations
from math import gcd
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
folders=[here]+[d/scope for d in here.parents]+[here.parent/'r144_leads/replay_repo'/scope]
pins={'ward_remaining144.md':'a5d5c39168f18c2c26eedb7a034864fe1b6e5e49','majority_filter144.md':'b09ad564b18290551eb7f5c71b4dab076d420d54','ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1','ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a','ward_locality_split142.md':'f50d2d14176a51ef8f130b0529c3809096e87ad4','ward_radial143.md':'19968dcd04c41c5cb153ebab174f652e394b979c','ward_radial_referee143.md':'75ba50f0e20a22a651872d483afbcfd98ff1ec3c','good_domain141.md':'bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0','local_center_decoder_candidate.md':'fee7d7d66e272429b4f7a2557150679673f9e5ca','local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff','clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4'}
for name,oid in pins.items():
    assert any(sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==oid for dd in folders if (p:=dd/name).is_file() for raw in [p.read_bytes()]),name

# Recurrence for total failures <=r: power-series coefficient of prod a/(1-(1-a)u).
def cdf(par,r,mod=0):
    a0=[1]+[0]*r
    for a in par:
        h=[0]*(r+1)
        for j,b in enumerate(a0):
            v=a*b+((1-a)*h[j-1] if j else 0)
            h[j]=v%mod if mod else v
        a0=h
    return sum(a0)%mod if mod else sum(a0)

# Large reduced exact cyclic orders incl noninteger N/l. Embed roots in F_p:
# modular arithmetic checks coefficient identities, not complex sign inequalities.
p=998244353; inv4=pow(4,-1,p);checks=0
for N,l in ((2**15,211),(2**18,513),(2**19,671),(2**19,337),(2**17,513),(2**18,2048),(2**18,1025)):
    r0=pow(3,(p-1)//N,p); assert pow(r0,N,p)==1 and pow(r0,N//2,p)!=1
    d=N//(256*l);D=1+34*d
    assert 4*l<=N and (not d or (4*D+2)*l<=N)
    angles=[pow(r0,i*l,p) for i in range(1,d+1)]
    def f(z):
        return ((1-z)*cdf([((z-v)*(z-pow(v,-1,p))*inv4)%p for v in angles],16*d,p))%p
    for n in range(-d,d+1):
        assert f(pow(r0,l*n,p))==0
        checks+=1
    assert (d+1)*256*l>N
    # Algebraic detailed balance under endpoint shifts, using unitary-time
    # polynomial F(z)^2 as coefficients via Fourier interpolation (full degree).
    # Interpolate at an auxiliary small cyclic transform, NOT physical theta.
    M=1
    while M <= 2*D: M*=2
    root=pow(3,(p-1)//M,p)
    val=[pow(f(pow(root,j,p)),2,p) for j in range(M)]
    cs=[(sum(v*pow(root,-j*k,p) for j,v in enumerate(val))*pow(M,-1,p))%p for k in range(M)]
    assert sum(cs)%p==0 and all(v==0 for v in cs[2*D+1:])
    q=11; t=pow(q,l,p); span=max(0,l//16)
    fold=(pow(q,l,p)*f(t)**2 + pow(q,N-l,p)*f(pow(t,-1,p))**2)%p
    def sig(h):
        return sum(c*(pow(q,(j+1)*l+h,p)+pow(q,N-(j+1)*l-h,p)) for j,c in enumerate(cs[:2*D+1]))%p
    assert sig(0)==fold
    lhs=sum(sig(v-u) for v in (0,span) for u in (0,span))%p
    rhs=fold*(1+pow(q,span,p))*(1+pow(q,-span,p))%p
    assert lhs==rhs
    checks+=2
rc=0
for d in range(4):
    # Real trace coefficients can be any rational cosine in [1/2,1], a
    # larger class than required. Use rational points on the unit circle.
    cos=[(1-x*x)/(1+x*x) for x in [Q(1,13),Q(1,32),Q(1,101)][:d]]
    def ff(t):
        return (1-t)*cdf([(1-2*c*t+t*t)/4 for c in cos],16*d)
    D=1+34*d
    for t in [Q(1,16),Q(1,4),Q(1,3),Q(1,2),Q(3,4),Q(7,8),Q(127,128)]:
        assert 0<=ff(t)<=1-t and t**(2*D)*abs(ff(1/t))<=2*(1-t)
        if t<=Q(1,4): assert ff(t)>=Q(3,8)
        rc+=1

# Enumerate noncollapsed T^4 (periodic wrap!), actual oriented faces
# and each star; flat exterior makes each incident oriented trace equal q_0.
S=4
def shift(x,j):
    a=list(x);a[j]=(a[j]+1)%S;return tuple(a)
star={}
for x in product(range(S),repeat=4):
    for j,k in combinations(range(4),2):
        for edge,sign in (((x,j),1),((shift(x,j),k),1),((shift(x,k),j),-1),((x,k),-1)):
            star.setdefault(edge,[]).append(((x,j,k),sign))
assert len(star)==4*S**4
for incidences in star.values():
    assert len({a for a,b in incidences})==6 and sum(b for a,b in incidences)==0
    for t in [Q(1,64),Q(1,48),Q(1,32),Q(1,2),Q(-1,2)]:
        beta=16;k=6*beta
        starmax=max(i*(1-t) for i in range(7))
        assert (starmax<6-Q(3,beta))==(t>Q(3,k))
print(f'PASS R145 independent: {len(pins)} genuine source blobs; {checks} finite-field cyclic zeros/two-arc/independent smear identities; {rc} rational thermal pairs; {len(star)} periodic six-stars with exact flat cap at 5 traces each.')
