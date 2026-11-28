from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import isqrt
from itertools import product,combinations
import json
f='e07_kl_b_source_annulus.py'; E={}
exec(Path(f).read_text().split('# Odd antipodal')[0],E)
j=E['t'];q,e,b,c=(j['q'],((5,0,0,1),0),j['b'],j['c'])
p,r,k,l=map(j.__getitem__,('p','r','k','l'))
read=lambda k:json.loads(Path(k).read_text())
# Outward sqrt only from integer numerator/denominator.
def sq(x):
    s=10**16; x*=s*s; a=isqrt(x.numerator//x.denominator)
    return F(a+(a*a*x.denominator<x.numerator),s)
word,plane=j['word'],j['plane']
sl=list(product(range(6),repeat=3))
# Literal native original C=D3−D2 (half), each Dt has diff(F) in
# two disjoint temporal sets. p/r left arbitrary simultaneously;
# q/e/k/l never enter a direct color source.
base=F('.01001') # native eps1/200 chord .009999875 + maximal collar/shift
assert F(1,100)+E['hi']+E['Q1']<base
terr=[F(0),F(0)]
physical_counts={}
for t0 in (2,3):
    for xyz in sl:
        for mu,nu in combinations(range(4),2):
            pl=plane(mu,nu)
            n=0
            for t in (t0,t0+1):
                for i in range(4):
                    v=word((t,*xyz),pl[i:]+pl[:i])
                    assert not ({q,e,k,l}&set(v))
                    n+=sum(v.count(z)for z in (p,r))
            # Each native curvature color vector is half the sum of
            # four fundamental plaquette-vector parts. Chord-to-I
            # base bound per plaquette 4r0. Replacing a free unit
            # quaternion can add <=2 in each affected leaf.
            df=16*base+n
            terr[t0-2]+=df*df
            if n:physical_counts[str((t0,xyz,mu,nu))]=n
# Exact Clifford Frobenius orthogonality checks analytically:
# distinct Hermitian-gamma bivectors have trace inner product zero,
# multiplying common gamma0 unitary preserves; norm squared is 4.
# Distinct same-time sites also occupy disjoint 12 columns.
# Each time difference copies ± onto two disjoint slices. Two times
# may overlap, so apply triangle across the original factor one-half.
Csparse=sq(2*terr[0])+sq(2*terr[1])
assert Csparse<F("26.06633")
# Old compounded native Pf/W raw logs and actual b derivative source
# incidence still used, but now every G0/G1/G2 uses verified C port.
S=E['s0']; J=E['J2']; t=E['theta']; h=E['h']; c1=E['c1']
G0=2*S*Csparse*J
G1=2*S*(c1*J+Csparse*J**2*4)
G2=2*S*(c1*J+2*c1*J**2*4+Csparse*(2*J**3*16+J**2*8))
L1,L2,EX=(E[v]for v in ('L1','L2','E'))
M2=F(3,5)*(E['hi']**5-E['lo']**5)/(E['hi']**3-E['lo']**3)/(1-E['hi']**2/4)**3
pad=h*EX*(G2+2*L1*G1+(L2+L1*L1)*G0)*M2/2
den_pad=EX*(L2+L1*L1)*M2/2
pair='e07_kl_b_annulus_matched_pair.json'; old=read(pair)
need=F(old['directed']['b_pair_budget'])
assert 0<pad<need
# Same actual six-terms support and literal weights. Use exact common
# normalized before-b numerator margin, then true raw b variation
# relative to the once-normalized original D interpolation.
Rhi=(-need+pad)*(1-den_pad)
assert Rhi<0
# Transport true raw lower on retained entire target stage D:
# the very old two-shell gate supplies exact signed comparison D0.
base='e07_kl_b_annulus_matched_pair.py'; pre=Path(base).read_text()
K={};exec(pre[:pre.index('# Equal original Haar b')],K)
dlo=sum(a for a,_ in K['ds'])*K['dr']*(1-den_pad)
nhi=Rhi*dlo
assert nhi<0
vals=dict(C_F_upper=Csparse,raw_b_pad=pad,b_budget=need,matching_original_ratio_upper=Rhi,
 original_raw_N_upper_per_outer_Haar=nhi,b_D_relative_error=den_pad,actual_b_mean_theta2_cap=M2)
print('actual full physical source C F <=',float(Csparse), 'two time-square factors',*[float(z)for z in terr], 'source changing rows',len(physical_counts))
print('paired raw b curvature pad / budget',float(pad),float(need), 'closed margin',float(Rhi),'true raw N upper per b/outer Haar',float(nhi))
srcg='e07_angle_num_ports.py'; den='e07_full_e_den_ports.py'
files=[f,srcg,den,pair,base]
Path('e07_kl_b_annulus_sparse_native_curvature.json').write_text(json.dumps(dict(scope='true t2+t4 full b annuli all target m; p/r/e actual full, true w k/l and standing actual outer collar; no full exterior sign',
  directed={k:str(v)for k,v in vals.items()},nonzero_direct_source_letters=physical_counts,
  parents={f:sha256(Path(f).read_bytes()).hexdigest()for f in files}),indent=2))
