from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
import json
a=Path('e07_kl_wide_x_bulk_source_classes.json')
b=Path('e07_kl_wide_x_quiet_hessian_refined.json')
p=json.loads(a.read_text()); previous=json.loads(b.read_text())
assert previous['count']==835 and previous['operator_G']==2.22
X=p['classes'];n=X['bulk_clover'];E=p['dendpoint'];Z=p['dread'];R=p['Cprime_F_square_sum'];D=p['bulk_C_shift_F_square_coeff']
assert (n,E,Z,R,D)==(2989,6,101,111768,1597694)
root=lambda z:isqrt(z)+1
rho=F('4e-10');Rho=F('2.4e-9'); V=16*Rho
J=F('2.22');L=F('.68');C=F('1.7');Y=F('.000551')
# Exact original near-identity rest bound inherited at the positive x rule.
assert 2*F('.003601')+F('1.001e-6')+F('1e-9')+V<F('.0073')
# Bound total clover C motion by true slot overlap, not summing per-edge norms.
dC=root(D)*rho; assert dC<F('5.06e-7')
dY=J*V*Y
dCG=dC*J+C*J*J*V
Psum=E*C*J*Y+root(n*E)*(C*J*dY+Y*dCG)+n*dCG*dY
# C' and C'' share identical source support and each has F norm <= c_e.
# All read and endpoint norms bounded first at a common frozen state, then padded.
Cr=root(R*Z)*Y+root(n*R)*dY
Ce=root(R*E)*Y+root(n*R)*dY
g1=2*Cr+4*Psum
g2=2*Cr+8*J*Ce+2*(4+8*L)*Psum
pmax=F('1.021')/(1-7776*J*V/(1-J*V))
assert F('1.5e-7')+2*(dC*(Y+dY)+C*dY)<F('1.6e-7')
gc=F('1.6e-7')
l1=4*L*2+48*4*Rho
l2=4*(4*L+4*L*L)+48
Hsum=pmax*(g2+2*l1*g1+n*(l2+l1*l1)*gc)
pad=Hsum*F(3,10)*rho*rho/(1-rho*rho/4)
margin=F('4.14032e-18')-pad
assert Hsum<F(60) and pad<F('2.9e-18') and margin>F('1.24e-18')
out=dict(scope='835 enlarged quiet plus 2989 real clover caps, |m|<=1e-9, rotating w and complete x; remainder held fixed',sum_Cprime_support=float(Cr),sum_Cprime_endpoint=float(Ce),cofactor_G_second=float(g2),weighted_hessian_sum=float(Hsum),bulk_physical_chord=float(rho),bulk_averaged_pad=float(pad),strict_margin=float(margin),inputs={q.name:sha256(q.read_bytes()).hexdigest()for q in (a,b)})
Path('e07_kl_wide_x_bulk_clover_annuli.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
