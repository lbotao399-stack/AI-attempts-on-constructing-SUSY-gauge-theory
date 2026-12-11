"""R142 exact guards for two distinct spectra: original thermal and stochastic; not a mixing proof."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from math import prod
from collections import Counter

pins={
'good_domain141.md':'bbcd78327307c00b1669b5a4bc9eeeb2e4fec4d0',
'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',
'ward_review141.md':'df54c0deff7c1736b7630de50d896168011834a6',
'ward127.md':'b2632951aa62365ef79267b0f9095ae3464ac8be',
'diagonal_tangent133.md':'3107243a7e4332a9d8fe53f532a48e708c14ee72',
'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
'multitime_gauge_candidate.md':'22e2a91398944731008a761bcea767467f2c8df2',
'spectral_all_even_addendum.md':'b6cce2845664b5493c3b97946ff854266d9617ca',
'local_center_decoder_candidate.md':'fee7d7d66e272429b4f7a2557150679673f9e5ca',
'local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff',
'source_transfer_theorem.md':'75324f1cb1179284b54652d2eb2dc8f16e2087a5'}
here=Path(__file__).resolve().parent
nested=Path('n1/research/november_d06_rotation_recovery_20261203')
source_rel=Path('n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md')
paths=[here]
for a in here.parents:
    if (a/'n1/research').is_dir(): paths.extend([a/nested,(a/source_rel).parent]);break
else:
    # Authoring-stage fallback; exact replay in restored repository uses the actual declared paths.
    ws=here.parent
    paths.extend([ws/'r141_research',ws/'r141_leads/replay_repo'/nested,(ws/'r141_leads/replay_repo'/source_rel).parent])
for n,sha in pins.items():
    assert any(sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
               for d in paths if (p:=d/n).is_file() for b in [p.read_bytes()]),n

def lag(q,N,l,t): return (1-q**l)**2*(q**t+q**(N-t-2*l))
def phi(q,N,t): return q**(t%N)+q**(N-(t%N))
def dyad(N,l0):
    l=l0
    while 4*l<=N:
        yield l
        l*=2
nsm=nshort=nwave=ncaps=0
for N in [32,80,128,196]:
    for q in [F(1,5),F(7,8),1-F(1,N),1-F(1,N**3),F(1)]:
        for l in dyad(N,2):
            d=lag(q,N,l,l)
            assert 0<=d<=2*l*(1-q)*(1-q**N)
            assert d==phi(q,N,l)-2*phi(q,N,2*l)+phi(q,N,3*l)
            k=max(1,l//8)
            bs=F(0); left=Counter(); right=Counter()
            for u in range(k):
                left[u%N]+=F(1,k);left[(u-l)%N]-=F(1,k)
                right[(l+u)%N]+=F(1,k);right[(2*l+u)%N]-=F(1,k)
            assert sum(left.values())==0==sum(right.values())
            assert sum(x*x for x in left.values())==sum(x*x for x in right.values())==F(2,k)
            for (u,a),(v,b) in product(left.items(),right.items()):
                dist=min((u-v)%N,(v-u)%N); assert dist>=l-k+1
                bs+=a*b*phi(q,N,v-u)
                nwave+=1
            amp=F(sum(q**u for u in range(k))*sum(q**(-u) for u in range(k)),k*k)
            assert bs==d*amp>=d
            nsm+=1
        for W,L in product([F(1,N),F(5,N),F(1,3)],dyad(N,2)):
            short=list(l for l in dyad(N,2) if l<L)
            total=sum(min(F(1,l),W*W*l)*lag(q,N,l,l) for l in short)
            assert total<=2*W**2*L**2*(1-q)*(1-q**N)
            assert sum(min(F(1,l),W*W*l)/l for l in dyad(N,2))<=W**2*len(list(dyad(N,2)))
            nshort+=1
# Real CS mixed form in the actual same nonuniform thermal weight, including degenerate pairs.
for q,B1,B2,m1,m2 in product([F(3,5),F(7,8),F(1)],[-2,1],[3,0],[-4,1],[0,2]):
    vals=[lag(q,80,8,8),lag(q**2,80,8,8)*F(3,4),F(0)]
    def dot(a,b):return sum(x*y*z for x,y,z in zip(a,b,vals))
    b=[B1,B2,16];m=[m1,m2,-3];bp=[x+F(y,2) for x,y in zip(b,m)]
    approx=dot(bp,bp)-dot(b,b)-dot(m,m)/4
    assert approx==dot(b,m) and approx**2<=dot(b,b)*dot(m,m)
    ncaps+=1
# Df(H)[J] for f(s)=s^3-s on [-1,1], with complex Hermitian direction
# (Gaussian-rational entries as pairs). Check derivative via the actual matrix polynomial,
# then HS squared by |f'|<=2, incl repeated eigenvalues.
nf=0
for s in product([F(-1),F(-1,3),F(0),F(1,2),F(1)],repeat=3):
    sq=bound=F(0)
    for i in range(3):
        for j in range(3):
            re=F(i+j+1,7); im=F(i-j,9)
            j2=re*re+im*im
            si,sj=s[i],s[j]
            poly=si**2+si*sj+sj**2-1
            dd=(si**3-si-sj**3+sj)/(si-sj) if si!=sj else 3*si**2-1
            assert dd==poly
            sq+=j2*poly**2;bound+=4*j2
            nf+=1
    assert sq<=bound
# Exact scaling identities in the range L²=B0/W³ even when computed symbolically as L².
for N,W,nG in product([64,128,256],[F(1,16),F(1,64)], [F(1),F(3,5)]):
    B0=W**3+W*nG;L2=B0/W**3
    assert W**5*L2==W**2*B0 and 1/L2==W**3/B0
print(f'{len(pins)} true source pins; {nsm} folded cyclic smears, {nwave} actual wavelet products, {nshort} truncated dyadic budgets; {ncaps} mixed norm guards, {nf} divided-difference HS entries. PASS.')
