from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from mpmath import iv
import json,sys
iv.dps=38
inputs={}
def ld(n):
 p=Path(n);inputs[p.name]=sha256(p.read_bytes()).hexdigest();return json.loads(p.read_text())
def t(a):
 a=F(a);return iv.mpf(a.numerator)/a.denominator
def z(a):return iv.make_mpf(tuple(tuple(b)for b in a))
A=ld('e07_kl_wide_x_sphere_mass_rank_guard.json')
p=t(A['wide_opened_cap_pad'])
RG=ld('e07_kl_wide_x_sphere_mass_real_second.json')
R3=t(RG['third_raw_bound']);R4=t(A['fourth_bound']);h=t('2e-9')
f0=z(ld('e07_kl_wide_x_r_sphere_true_full_gate.json')['complete_sphere_raw'])
L=t('6.8e-6');M=f0-p-R3*L**3/6
assert M.a>0
if '--threshold' in sys.argv:
 print('actual same-cap Taylor residual budget',M,'radius',L)
 print('slope abs budget alone',M/L,'curvature abs budget alone',2*M/L**2);sys.exit()
fd=z(ld('e07_kl_wide_x_sphere_mass2n_gate.json')['newmass'])
g=z(ld('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
r=list(map(z,ld('e07_kl_wide_x_complete_r_radial_rule.json')['weights']))
y=[]
for k in ('a1','a2','a3','c0','c1','c2','c3'):
 a=[]
 for j in range(3):
  d=ld(f'e07_kl_wide_x_sphere_massm2n_{k}_{j}.json')
  assert f'm=-2e-9, r={k}' in d['scope'] and len(d['nodes'])==36
  a.append(z(d['even']))
 y.append(sum(f*w for f,w in zip(r,a)))
fl=g*(sum(y[:3])*2/15+sum(y[3:])*3/20)
# Centered derivatives, true source sign variation; no evenness assumed.
d1=(fd-fl)/(2*h)
d2=(fd+fl-2*f0)/h**2
b1=abs(d1)+R3*h*h/6
b2=abs(d2)+R4*h*h/12
print('negative mass exact common raw',fl)
print('actual derivative bounds',b1.b,b2.b)
res={}
for s in ('6.8e-6','6.5e-6','5e-6','2.5e-6','2e-6','1e-6','8e-9'):
 L=t(s)
 a=f0-p-b1*L-b2*L*L/2-R3*L**3/6
 res[s]=dict(strict_positive=bool(a.a>0),raw_lower=a.a._mpi_,same_law_ratio_lower=(a*4900/9).a._mpi_)
 print(s,a.a,(a*4900/9).a)
assert any(v['strict_positive']for v in res.values())
out=dict(scope='actual original complete p/r/x m nonzero interval via true two mass-secants and opened sphere caps, no ambient inference',new_negative_mass=fl._mpi_,first_abs=b1.b._mpi_,second_abs=b2.b._mpi_,radii=res,inputs=inputs)
Path('e07_kl_wide_x_sphere_mass_central_gate.json').write_text(json.dumps(out,indent=2)+'\n')
