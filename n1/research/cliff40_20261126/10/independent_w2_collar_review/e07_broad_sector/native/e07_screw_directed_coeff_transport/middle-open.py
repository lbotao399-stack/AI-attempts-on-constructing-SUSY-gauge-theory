import json,runpy,sys,contextlib,io
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import importlib.util
spec=importlib.util.spec_from_file_location('reduction',Path('middle-reduction.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
from opposite import Ib,overlap
m.E=[(0,0,0,0,0)]
kernel=m.exact_weights(20)[0]
tail=sum(Ib(n+1,8)[1]/4*overlap(24,0,n)*overlap(40,0,n) for n in range(21,80))+F(11,4)**64*F(4**81,factorial(81))
Klo,Khi=kernel.l-tail,kernel.h+tail
assert F(0)<Klo<Khi<F(6)
Dhi=25*Khi
J=json.loads(Path('middle-strict.json').read_text())
nlo,nhi=map(F,J['raw_interval_exact']);assert nhi<0
# 48-port angular control from middle-directed.py; exact outward assembly.
fn=Path('middle-directed.py')
sys.argv=[str(fn)]+sys.argv[1:]
with contextlib.redirect_stdout(io.StringIO()):c=runpy.run_path(str(fn),run_name='__main__')
Ke=c['K'];QP=1/(1-2*Ke);mp=c['Mp'];m0=c['Mbase']+2*QP*mp
m1=2*QP**2*mp
logw=48+12*QP*Ke
assert m0<F(1,20) and logw<61
# Midpoint angles, then all other 5180 links simultaneously. Same physical G4 denominator.
h=F(1,2**39);eps=F(1,2**50)
D4=Dhi/(1-logw*h)
Nang=D4*(logw*m0+m1)*h
q=57*8*eps; n=15552
W=512*eps+64*7754*eps**2
lpf=(48*(57+2)*8*eps+165888*eps**2+n*q*q/(2*(1-q)))/2
r=W+lpf
assert r<1
Fs=F(7)
de=720*eps
dmark=(de*57/(1-q)*(Fs+de)+Fs*57**2*8*eps/(1-q)*(Fs+de)+Fs*57*de)/216
B=D4*(m0*r+dmark)/(1-r)
Nhi=nhi+Nang+B
assert Nhi<0
d4=D4/(1-r)
# Geodesic band about pi/2, with w axis unrestricted by colour conjugacy.
# Native w Haar radial dmu=(2/pi) sin^2(theta)dtheta times uniform S2.
assert h<F(1,4)
# sin(theta)>=1/2 in this band; (2/pi)*2h/4>h/4 since pi<4.
mass=h/4
# Product of 5180 true Haar caps: epsilon^3/48 each; finite positive.
ratio=Nhi/d4
out=dict(status='STRICT_NEGATIVE_G4_ORIGINAL_AMBIENT_PATCH_ONLY',bare_kernel_interval=[str(Klo),str(Khi)],
bare_kernel_display=[float(Klo),float(Khi)],phase_zero_sector='theta=pi/2, w0=0',
 negative_center_normalized_upper_exact=str(nhi/Dhi),negative_center_normalized_upper_display=float(nhi/Dhi),
 whole_angle_band_half_width=str(h),other_5180_chord=str(eps),angle_band_Haar_lower=str(mass),
 additional_ambient_Haar_lower_formula='(epsilon^3/48)^5180',bend_loss_display=float(Nang),ambient_loss_display=float(B),
 negative_conditional_upper_exact=str(ratio),negative_conditional_upper_display=float(ratio),
 no_new_factors_or_coefficient_nodes=True)
print(json.dumps(out))
