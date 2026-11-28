from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json,sys
from mpmath import iv
iv.dps=38
weights={}
def get(name):
 p=Path(name);weights[p.name]=sha256(p.read_bytes()).hexdigest()
 return json.loads(p.read_text())
def q(x):
 v=F(x);return iv.mpf(v.numerator)/v.denominator
def ivm(a):return iv.make_mpf(tuple(tuple(x)for x in a))
def dec(z):
 s,m,e,_=z;return (-1)**s*F(m)*F(2)**e
G=get('e07_kl_wide_x_sphere_mass_analytic_guard.json')
ref=get('e07_kl_wide_x_r_sphere_true_full_gate.json')
old=ivm(ref['complete_sphere_raw'])
RR=get('e07_kl_wide_x_sphere_mass_real_second.json')
pad=q(G['wide_opened_cap_pad']); M2=q(RR['second_raw_bound']); h=q('2e-9')
mo=q('7e-9'); R8=q('8e-9')
for R in (mo,R8,q('3e-8')):
 allowed=h*(old.a-pad-M2*R*(h+R)/2)/R
 assert allowed.a>0
 print('secant increment goal at mass',R,':',allowed,'relative:',allowed/old)
if '--threshold' in sys.argv:sys.exit()
p=ivm(get('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
rad=get('e07_kl_wide_x_complete_r_radial_rule.json')
W=list(map(ivm,rad['weights']))
A=[]
for k in ('a1','a2','a3','c0','c1','c2','c3'):
 S=[]
 for n in range(3):
  d=get(f'e07_kl_wide_x_sphere_mass2n_{k}_{n}.json')
  assert len(d['nodes'])==36 and f'm=2e-9, r={k}' in d['scope']
  v=ivm(d['even'])
  assert v.delta.b<iv.mpf('1e-35')
  S.append(v)
 A.append(sum(w*s for w,s in zip(W,S)))
new=p*(sum(A[:3])*2/15+sum(A[3:])*3/20)
diff=new-old
slope=abs(diff)/h+M2*h/2
# True same-law opened support pad, already revalidated over ±1e-8.
# Signed radius clearances use a genuine single full-geometry mass node,
# not aggregation of unvalidated approximate per-axis small-m behavior.
print('true directed mass +2e−9 raw',new,'delta',diff,'slope abs upper',slope.b)
Rads={}
for r in ('3e-8','2.8e-8','8e-9','7e-9','6e-9','2e-9'):
 t=q(r); L=old-pad-slope*t-M2*t*t/2
 Rads[r]=dict(raw_lower=L.a._mpi_,repaired_ratio_lower=(L*4900/9).a._mpi_,certified=bool(L.a>0))
 print(r,L.a,(L*4900/9).a)
assert any(z['certified']for z in Rads.values())
out=dict(scope='true full relative-r spherical p/r/x integration, actual opened wide caps, physical signed nonzero mass secant certification',newmass=new._mpi_,difference=diff._mpi_,slope_abs_upper=slope.b._mpi_,radii=Rads,inputs=weights)
Path('e07_kl_wide_x_sphere_mass2n_gate.json').write_text(json.dumps(out,indent=2)+'\n')
