from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
# q fixed-axis theta range includes theta0=2 arctan(2.5e-7), its negative, zero.
T=F('5.000003e-7'); assert 2*F('2.5e-7')<T-F('2e-13')
d=2*(T+F('5e-7'))
J0=F(12); J=F(13); C=F('1.7')
assert J0/(1-J0*d)<J
GS=F('.000551')
assert F('.00055')/(1-J0*d)<GS
P=F('1.021'); L=4*J0*d/(1-J0*d)
assert F('1.02')/(1-L)<P
g0=F('3e-8');ga=F('1.5e-7')
assert g0+2*C*GS*J*d<ga
dD=F(2);ddD=F(4)
l1=4*J*dD;l2=4*(J*ddD+(J*dD)**2)
g1=2*C*GS*J*dD
g2=2*C*GS*(J*ddD+2*(J*dD)**2)
H2=P*(g2+2*l1*g1+(l2+l1*l1)*ga)
assert H2<14
# At fixed original p/r center, global color-1 conjugation exactly
# rotates whole transverse circle, and θ→−θ by azimuth π.
# So F′(0)=0 and pure radial pad≤sup H2·sup |θ|·|θ−θ0|.
tw=F('2e-13')
radial=H2*T*tw
# Then open true 3D SU2 cap around every center in that circle band.
rho=F('2e-17')
delta=2*rho
eG=2*C*GS*J*delta/(1-J*delta)
lp=4*J*delta/(1-J*delta)
opened=P*(eG+lp*(ga+eG)/(1-lp))
margin=F('4.185e-18')-radial-opened
assert margin>F('1.8e-18')
print('radial pad',float(radial),'3D cap pad',float(opened),'joint margin',float(margin))
src='e07_kl_wide_x_frozen_w_gate.json'
Path('e07_kl_wide_x_frozen_w_rotating_gate.json').write_text(json.dumps(dict(scope='full azimuth transverse to color1, fixed p/r/rest and original complete x, |m|<=3e-11',radial=float(tw),cap=float(rho),H2=float(H2),margin=float(margin),source_sha=sha256(Path(src).read_bytes()).hexdigest()),indent=2)+'\n')
