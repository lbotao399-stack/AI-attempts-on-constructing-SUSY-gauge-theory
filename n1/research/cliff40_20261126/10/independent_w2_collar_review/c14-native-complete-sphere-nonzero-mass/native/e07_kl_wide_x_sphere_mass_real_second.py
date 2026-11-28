from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
p=Path('e07_kl_wide_x_sphere_mass_rank_guard.json')
D=json.loads(p.read_text())
b=F(D['physical_guard_mass'])
J=F('2.22'); P=F('1.046'); C=F('1.73');Y=F('.000612');g=F('.000085')
f=2/(1-2*b); d=F('1.06')
L=F('.297')+b*F('.115')/(1-2*b)
j2=F('.115')/(1-2*b)**2
j3=f*j2
sx1=d*j2/(1-d*L)
le1=4*sx1
v2=2*d*j3/(1-d*L)
v3=6*d*f*j3/(1-d*L)
le2=4*(v2+sx1**2)
le3=4*(v3+3*sx1*v2+2*sx1**3)
for d in (F('.004002'),F('.004002'),F('1.001e-6')):
 v=d*J**2/(1-d*J)
 le1+=4*v
 u2=2*d*J**3/(1-d*J)
 u3=6*d*J**4/(1-d*J)
 le2+=4*(u2+v*v)
 le3+=4*(u3+3*v*u2+2*v**3)
g1=2*C*J*Y; g2=4*C*J**2*Y
K=P*(g2+2*le1*g1+(le2+le1**2)*g)
assert K<F('.034')
g3=12*C*J**3*Y
K3=P*(g3+3*le1*g2+3*(le2+le1**2)*g1+(le3+3*le1*le2+le1**3)*g)
assert K3<F('.30')
print('actual real third raw derivative bound',float(K3))
print('actual finite-rank real |dlogP|, |d²logP|, |F″|',*[float(x)for x in (le1,le2,K)])
out=dict(scope='real m second derivative on true original frozen complete sphere, ±7e-6, positive exact x Gauss nodes and physical Pref factoring',first_log_relative_Pf=str(le1),second_log_relative_Pf=str(le2),second_raw_bound=str(K),third_log_relative_Pf=str(le3),third_raw_bound=str(K3),source_sha=sha256(p.read_bytes()).hexdigest())
Path('e07_kl_wide_x_sphere_mass_real_second.json').write_text(json.dumps(out,indent=2)+'\n')
