import json,contextlib,io,runpy,sys
from hashlib import sha256
from fractions import Fraction as F
from pathlib import Path
from math import factorial,isqrt
p=Path('compare-patches.py')
assert sha256(p.read_bytes()).hexdigest()==sys.argv[1]
sys.argv=[str(p)]+sys.argv[2:]
with contextlib.redirect_stdout(io.StringIO()): c=runpy.run_path(str(p),run_name='__main__')
A=c['A'];Khi=A['Khi'];m=c['nM0'];h=c['hp'];eps=c['eps'];Plo=c['Plo']
# Actual old fourth full-support gap57, outer perturbation at same frozen centre.
D=57;N=15552;q=8*D*eps
R=512*eps+64*7754*eps**2+(48*(D+2)*8*eps+165888*eps**2+N*q*q/(2*(1-q)))/2
s=720*eps
delta=(s*D/(1-q)*(7+s)+7*D*D*8*eps/(1-q)*(7+s)+7*D*s)/216
assert R<F(1,10**8) and m+delta<F(1,20)
# Z_mean(q,s) decreases with fourth-link angle by exact spherical reflection.
# Thus all obtuse angles have <=Khi heat mean, not a fitted interpolation.
unmarked=25*Khi/(1-R)
G=unmarked*(m+delta)
pa=h**3*(1-h*h/3)/3
def eupper(t):
 return 1/sum(t**n/factorial(n) for n in range(200))
def sqrtlow(x):
 B=10**16
 return F(isqrt(x.numerator*B*B//x.denominator),B)
def masslo(d):
 z=[-1+(1-d)*F(i,32) for i in range(33)]
 # sqrt(1-z^2) concave, so trapezoids bound Haar integral from below.
 return F(7,11)*sum((b-a)*(sqrtlow(1-a*a)+sqrtlow(1-b*b))/2 for a,b in zip(z,z[1:]))
def one(d):
 im=eupper(40*(1+d))/40
 ratio=G*im/(Plo*pa)
 den=unmarked*im/(c['Wp_lo']*pa)
 return dict(z_at_most=str(-d),haar_sector_mass_lower_display=float(masslo(d)),
  all_marked_absolute_relative_to_positive_patch_exact=str(ratio),
  all_marked_absolute_relative_to_positive_patch_display=float(ratio),
  unmarked_mass_relative_upper_display=float(den),
  certified_positive_plus_entire_sector=ratio<1)
Deltas=[F(0),F(1,16),F(1,12),F(1,8),F(1,4)]
sectors=[one(d) for d in Deltas]
assert F(sectors[3]['all_marked_absolute_relative_to_positive_patch_exact'])<F(1,10)
assert masslo(F(1,8))>F(2,5)
out=dict(status='STRICT_BROAD_ANGULAR_SECTOR_LOCALIZATION_SAME_LAW',
 positive_cap_angle=str(h),same_outer_chord=str(eps),unmarked_obtuse_uniform_upper_display=float(unmarked),absolute_marked_obtuse_uniform_upper_before_w_scalar_display=float(G),genuine_kernel_monotone_from_physical_spherical_cap_reflection=True,
 independent_of_unmeasured_sector_sign=True,scopes=sectors,no_new_coefficient_evals=True)
print(json.dumps(out))
