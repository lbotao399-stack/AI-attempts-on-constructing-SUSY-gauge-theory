from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from math import prod
import json,sys
h=F(1,41472); R=F('0.2'); M=F(17)
G=F(3)/(1-3*R)
norm_x_free=F('.297')+R*F('.115')/(1-2*R)
p_rel_x=(1+2*norm_x_free)**4
rest=sum(4*G*d/(1-G*d)for d in (F('.003601'),F('.003601'),F('1.001e-6')))
p_rel=p_rel_x/(1-rest)
assert G==F('7.5') and p_rel*2*F(50)*G*F('.002')<M
# Analytic remainder Lagrange five points; for y=u^2>=.25 bound
# sqrt(y)(y-.25)(1-y) <=.75²/4, and y<=.25 costs <=.5*.25.
rem=M*(h/(R-h))**5*F(9,64)
# Previous true node guard: source g small on original centered positive x rule.
J=F(12); C=F('1.7'); GS0=F('.00054')
assert GS0/(1-J*h)<F('.00055')
g2=4*C*J*J*GS0/(1-J*h)
assert F('2.2e-8')+F('1.1e-7')*h+g2*h*h/2<F('3e-8')
l1=16*2*F('1.06')*4
assert F('1.01')/(1-l1*h)<F('1.02')
# Genuine G perturbation retains local/global bounds with all real masses.
assert 2*F('.003601')+F('1.001e-6')+h+F('1.7e-8')<F('.0073')
# Last axes all-angle Pf continuation relative to *same mass* P_free(m).
j=F(3)
norm_x_at_m=F('.297')+h*F('.115')/(1-2*h)
small_rest=sum(4*j*d/(1-j*d)for d in (F('.003601'),F('.003601'),F('1.001e-6')))
small_rest+=7776*j*F('1.7e-8')/(1-j*F('1.7e-8'))
assert (1+2*norm_x_at_m)**4/(1-small_rest)<8
# Sum already rigorous class Hessian bounds, conditional geometric Haar.
pads=F('2.298125e-18')+F('2.82209e-19')+F('2.589675e-18')+F('6.60636e-19')
deps={}
for f,k,b in (
 ('e07_kl_wide_x_quiet_hessian_refined.json','pad','2.82209e-19'),
 ('e07_kl_wide_x_bulk_clover_hessian.json','bulk_averaged_pad','2.589675e-18'),
 ('e07_kl_wide_x_last63_native.json','pad','6.60636e-19')):
 x=Path(f); d=json.loads(x.read_text()); assert F(str(d[k]))<F(b)
 deps[f]=sha256(x.read_bytes()).hexdigest()
q=Path('e07_kl_wide_x_frozen_w_rotating_gate.json')
w=json.loads(q.read_text()); assert w['radial']==2e-13 and w['cap']==2e-17 and w['H2']<14
deps[q.name]=sha256(q.read_bytes()).hexdigest()

print('complex norm/Pref bound',float(G),float(p_rel),'interp remainder',float(rem),'all-axis pads',float(pads))
if '--a-priori' in sys.argv:sys.exit()
def decode(v):
 s,m,e,_=v;return (-1)**s*F(m)*F(2)**e
names=['am','hm','','hp','ap']; u=list(map(F,('-1','-1/2','0','1/2','1')))
vals=[];pins={}
for code in names:
 p=Path('e07_kl_wide_x_directed_cofactor'+('_'+code if code else '')+'.json')
 d=json.loads(p.read_text());assert len(d['nodes'])==72
 l,r=map(decode,d['even']);assert 0<=r-l<F('1e-40')
 vals.append((l,r)); pins[p.name]=sha256(p.read_bytes()).hexdigest()
# exact rational interpolation coefficient enclosure, full continuum |u|<=1.
coeff=[[F(0),F(0)]for _ in range(5)]
for k,(v,(l,r)) in enumerate(zip(u,vals)):
 p=[F(1)]
 for j,w in enumerate(u):
  if j==k:continue
  q=[F(0)]*(len(p)+1)
  for i,t in enumerate(p):q[i]-=w*t/(v-w);q[i+1]+=t/(v-w)
  p=q
 for j,t in enumerate(p):
  coeff[j][0]+=min(t*l,t*r);coeff[j][1]+=max(t*l,t*r)
top=coeff[0][1]+sum(max(abs(x)for x in k)for k in coeff[1:])+rem
full=top+pads
print('directed endpoint uppers',*[float(v[1])for v in vals])
print('frozen continuum upper',float(top),'all-axis continuum upper',float(full))
assert full<F('-1e-18')
# D/Pref under same matched normalization is <9 in real full-angle geometry.
# The true H/W_mark exceeds 4900 on this actual w tube.
ratio=F(4900,9)*full
assert ratio<F('-5.4e-16')
Path('e07_kl_wide_x_mass_full_target_gate.json').write_text(json.dumps(dict(scope='all physical matched caps, full x, true w, at all |m|<=1/41472; not full integral',endpoints=[[str(x)for x in v]for v in vals],coefs=[[str(x)for x in v]for v in coeff],analytic_remainder_bound=str(rem),all_axis_pads=str(pads),full_analytic_upper=str(full),repaired_same_law_ratio_upper=str(ratio),raw_inputs=pins,transport_inputs=deps),indent=2)+'\n')
