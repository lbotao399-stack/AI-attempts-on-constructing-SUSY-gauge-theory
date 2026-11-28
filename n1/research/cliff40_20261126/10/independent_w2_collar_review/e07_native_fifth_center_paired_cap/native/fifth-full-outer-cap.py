from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import contextlib,io,json,runpy,sys
files={'fifth-mode-majorant.py':'6b2577251f38a6c0125b10d4a7857e1218d9e349ae2f34cb6f4157a8c9192001','allw-den-range.py':'ab76c506292c3ea4f433b2776d3b2dfe1f57dd8b5f95777b6298b5c18da46034', 'allw-block00-integrate.json':'2d3ddbe2ce9b3e831b7e97dc528184f77ae20c39e556f50cf60c5500fc646cfd'}
for n,v in files.items():
 if v:assert sha256(Path(n).read_bytes()).hexdigest()==v
argv=sys.argv[:]
def run(n):
 sys.argv=[n]+argv[1:]
 with contextlib.redirect_stdout(io.StringIO()):return runpy.run_path(n,run_name='__main__')
x=run('fifth-mode-majorant.py');y=run('allw-den-range.py');z=x['z']
Z5=z['Dhi'];Z0=y['bare'][1];T=y['T']
A,B=map(F,json.loads(Path('allw-block00-integrate.json').read_text())['full_710_raw_exact'])
P=x['Pmax'];e=x['e'];S=x['S'];M=x['M'];i=1/(1-2*e)
G=2*e*i
p1=6*G; p2=6*(4*e*i+G*G)+p1*p1
o1=2*S*i*i;o2=S*(4*i*i+8*e*i**3)
def cap(a):
 # |Wilson shared-face log W'|<=8, |log W''|<=8.
 # W(t)/W(0)<=e^(8a)<=1/(1-8a).
 return Z0*z['sqrtup'](T[0][1]*T[2][1])/4*P*(o2+2*(8+p1)*o1+(72+16*p1+p2)*M)/(1-8*a)
# Use the exact rational aperture; retain a pointwise same-law sign bound.
a=F(1,20480);L=A-cap(a)*a*a/2;U=B+cap(a)*a*a/2
assert L>0 and a<=F(1,100)
# Z24/e^24 <= sqrt(2/pi)/24^(3/2)<1/100, using pi>3.
assert F(2,3)<F(24**3,100**2)
# On sine cap, Haar >=a^3/5: sin(t)>99/100 t, pi<22/7.
assert F(7,11)*F(99,100)**2/3>F(1,5)
# exp(24(cos t-1))>=exp(-12a²)>=1-12a².
mu=20*a**3*(1-12*a*a)
lower=L*mu/Z5
# Match every north h with -h. Adjoint fermions and source row are identical,
# but the original density ratio includes BOTH the +24h0 tilt and shared face.
assert 48*(1-a*a/2)-16>31
south_raw=F(2,5)**31 * Z0*z['sqrtup'](T[0][1]*T[2][1])/4*P*M/(1-8*a)
pair=(L-south_raw)*mu/Z5
assert pair>F(2,10**21)
def enclosed(f):
 b=1<<160
 return [str(F(f.numerator*b//f.denominator,b)),str(F(-(-f.numerator*b//f.denominator),b))]
print(json.dumps(dict(status='ACTUAL_FOUR_NATIVE_SPHERES_AND_COMPLETE_NORTH_S3_ANGLE_CAP',
aperture_radians_exact=str(a),all_four_q_s_r_w_independent_full_spheres=True,
 native_h_uniform_directions='entire S2 at every angle from 0 to aperture',
 h_cap_positive_raw_lower_exact=enclosed(L)[0],h_cap_positive_raw_upper_exact=enclosed(U)[1],
 h_cap_raw_range_display=[float(L),float(U)],qsrw_integral_second_derivative_upper_display=float(cap(a)),
 h_cap_tilt_mass_lower_exact=str(mu),h_cap_tilt_mass_lower_display=float(mu),
 same_full_fifth_Z_normalized_paired_caps_contribution_strict_lower='2e-21',
 same_full_fifth_Z_normalized_paired_caps_contribution_lower_display=float(pair),
 north_weight_equivalent_south_abs_raw_upper_display=float(south_raw),
 same_full_fifth_Z_normalized_cap_contribution_lower_display=float(lower),
 remaining_h_angular_complement_unresolved=True)))
