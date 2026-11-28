from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
J=F('2.22'); L=F('.68'); C=F('1.72'); Y=F('.000607'); P=F('1.032')
a=F('1.112'); Y0=F('.00054'); G0=F('2.2e-8'); D=F('.003603'); dc=F('.01801')
assert a*(1+J*D)*Y0<Y
assert F('1.69')+dc<C
assert a*(G0+2*F('1.69')*J*D*Y0)+2*dc*Y<F('.000039')
# Actual p and r distinct, each rank eight; .003603 bound includes
# m0 all near-angle source variation, actual S ∝sin(p).
lp=sum(4*L*d/(1-L*d)for d in (D,D,F('2.001e-6')))
assert F('1.01')/(1-lp)<P
g=F('.000039')
# True full x Gaussian-node guards at fixed p/r radii. New r angular
# direction opened in a genuine angular cap, all x/r Wilson faces stable.
dR=F('2.01e-17')
gR=2*(10*dR*Y+C*J*2*dR*Y)/(1-J*2*dR)
RN=P*(gR+4*J*2*dR*(g+gR)/(1-J*2*dR))
# Original w center, real radius/transverse angular caps.
l1=8*J;l2=16*(J+J*J)
g1=2*C*Y*J*2;g2=2*C*Y*(J*4+2*(J*2)**2)
wcurv=P*(g2+2*l1*g1+(l2+l1*l1)*g)
dw=F('4e-17')
dg=2*C*Y*J*dw/(1-J*dw)
lw=4*J*dw/(1-J*dw)
wpad=wcurv*F('5.000003e-7')*F('2e-13')+P*(dg+lw*(g+dg)/(1-lw))
rho=F('1e-9'); cap=F('4e-10')
l1=8*L+192*rho;l2=16*(L+L*L)+48
half=lambda b:F(3,10)*b*b/(1-b*b/4)
root=lambda n:F(isqrt(n)+1)
q=835;db=14*rho
A=C*J*J*db;B=Y*J*db
pp=P/(1-7776*J*db/(1-J*db))
S=7*C*J*Y+77*(C*J*B+Y*A)+q*A*B
gq=g+2*C*B
qpad=pp*(2*(4+8*L)*S+2*l1*4*S+q*(l2+l1*l1)*gq)*half(rho)
W=json.loads(Path('e07_kl_wide_x_bulk_source_classes.json').read_text())
ec,rd,n,cu,cc=(W['dendpoint'],W['dread'],W['classes']['bulk_clover'],W['Cprime_F_square_sum'],W['bulk_C_shift_F_square_coeff'])
v=16*rho
dC=root(cc)*cap;dY=J*v*Y
dCG=dC*J+C*J*J*v
pp=P/(1-7776*J*v/(1-J*v))
ss=ec*C*J*Y+root(n*ec)*(C*J*dY+Y*dCG)+n*dCG*dY
cr=root(cu*rd)*Y+root(cu*n)*dY
ce=root(cu*ec)*Y+root(cu*n)*dY
g1=2*cr+4*ss
g2=2*cr+8*J*ce+2*(4+8*L)*ss
gc=g+2*(dC*(Y+dY)+C*dY)
bpad=pp*(g2+2*l1*g1+n*(l2+l1*l1)*gc)*half(cap)
rough=RN+wpad+qpad+bpad+F('6.23e-19')
print('r angular/w/quiet/clover/total uniform extra pads',*[float(s)for s in (RN,wpad,qpad,bpad,rough)])
assert rough<F('7.4e-18')
