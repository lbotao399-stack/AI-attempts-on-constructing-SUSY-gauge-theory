from pathlib import Path
from fractions import Fraction as F
from math import factorial
from hashlib import sha256
import json
p=Path('e07_kl_two_source_link_holdout.py')
e={};exec(p.read_text().split("base='e07_kl_b_extended")[0],e)
g=e['G'];q,b,c,x=(e[k]for k in ('q','b','c','xx'));E=((5,0,0,1),0)
assert not(set((q,b,c,E))&set(g['tree'])) and len(set((q,b,c,E,x)))==5
assert x not in e['B0']
assert all(not (set(w)&{q,b,c,E}) for w in e['hxb'])
wide='e07_kl_ambient_ratio_threshold.json';a=json.loads(Path(wide).read_text())
# Exact residue proof from original all-mode IBP gives negative a_m
# residues 2,3,4 modulo 6 for m>=146. The leading periodic coefficients
# are .5,1,.5 divided by m, mean 1/3 and beta_0=0. For 0<u<pi/3
# weighted sine sum is exactly pi/6 by the six-periodic sawtooth.
hard='E07_SIX_SHEETS_ACTUAL_H_ON_WHOLE_ANGLE.md'
s=Path(hard).read_text()
assert 'residues m mod6 = 2,3,4' in s
# H*sin constant term f0/3; explicit first-two-IBP residual guards.
elo,ehi=F('.0183'),F('.019')
piL,piH=F('3.14159'),F(22,7)
assert elo<elo*F('1.0001')<ehi
# Do not rely on assumed numerical e^-4: direct positive sum and tail.
def expB(x,n):
 m=sum(x**j/factorial(j) for j in range(n))
 b=x**n/factorial(n)
 return m+b, m+b/(1-x/(n+1))
L,U=expB(F(4),35)
assert 1/U>elo and 1/L<ehi
f0lo=elo*F('.866')
assert F('.866')**2<F(3,4)
tailA=F(2)/piL*(9*ehi+89*ehi*piH)
assert tailA<4
K=F(2)*ehi/piL
assert K<F('.013')
# Original a_m finite |a_m| <= (2/pi)*(2*pi/3)e^-4.
finite=(F(4,3)*ehi)*145*146/2+K*145
assert finite<300
u=F('1e-6')
assert expB(F(14),60)[0]>10**6
# m<=1e6 use |sin(mu)|≤mu, above use <=1; H_1e6<15.
err=300*u+4*(15*u+u)
M=f0lo/3-err
assert M>F('.0049')
# W' in prior W: b,c,e small actual .0005 caps; choose marked full
# Haar geodesic w<=1e-6, q=w b e c^-1 then fits actual .002 q cap.
r=F('.0005')
assert u+3*r<F('.002')
# Haar angle u lower chord u*(1-u²/24); same q-Jacobian as original.
v0=(u*(1-u*u/24))**3/24
assert v0>F('1e-20') and r**3/24>F('1e-12')
assert a['physical_nearflat_directions']==3888
Wgen=3884*10+3*12+20
# Same native full-x Pf proof (all m): gap factor >10^-3889
# and original shifted Wilson >10^-50, explicitly unscaled.
rawD=Wgen+3889+50
assert rawD==42835
assert M/u>4900
rawH=rawD-3
accepted=a['actual_A_D_and_abs_N_upper_pow10']
assert accepted-rawH==57320
print('true near-identity repair sin(u) H(u) >',float(M),'for 0<u<=',float(u))
print('actual unscaled full-x selected positive D >10^-',rawD,'and H/W marked scalar positive moment >10^-',rawH)
print('accepted signed deficit <10^-',accepted,'so missing signed mark-normalized mean resolution <10^-',accepted-rawH)
files=[str(p),wide,hard]
out=dict(scope='actual original fully Haar x and physically selected W-prime, marked scalar H/W positive all target; signed D4 cofactor mean still unknown',
  H_sin_lower=str(M),marked_cap_angle=str(u),normalized_H_min=str(M/u),
  D_lower_pow10=rawD,marked_scalar_moment_lower_pow10=rawH,need_signed_mark_normalized_mean_pow10=accepted-rawH,
  pins={f:sha256(Path(f).read_bytes()).hexdigest()for f in files})
Path('e07_kl_wide_x_mark_moment_obstruction.json').write_text(json.dumps(out,indent=2))
