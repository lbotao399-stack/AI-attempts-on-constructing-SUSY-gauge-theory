from fractions import Fraction as F
from pathlib import Path
from itertools import product,combinations
from hashlib import sha256
import json
E={}
geometry=Path('e07_kl_two_source_link_holdout.py')
exec(geometry.read_text().split("base='e07_kl_b_extended")[0],E)
q=E['q'];x=E['xx'];b=E['b'];c=E['c'];ee=((5,0,0,1),0)
assert not q in E['B0'] and all(q not in z for z in E['hxb'])
for t in (2,3,4):
 for s in product(range(6),repeat=3):
  for d,e in combinations(range(4),2):
   a=E['plane'](d,e)
   for j in range(4):
    assert q not in E['word']((t,*s),a[j:]+a[:j])
# Actual fixed b/e/c=I, so q=w, both physical quaternion cap and order exact.
rho=F('5e-17')
delta=2*rho
J=F(12);C=F('1.7');GS=F('.00055')
assert F('.00054')/(1-J*F(1,41472))<GS
L=4*(delta*J)/(1-delta*J)
# Shift log Pf relative to common positive native Pfree uses update rank<=8.
# Bound g with same native C/S, conservatively use direct Frobenius C bound.
dG=2*C*J*delta*GS/(1-J*delta)
assert F('2.2e-8')+2*C*GS*J*F('1e-9')/(1-J*F('1e-9'))<F('3e-8');gmax=F('3e-8')
dP=F('1.02')*L/(1-L)
pad=F('1.02')*dG+dP*(gmax+dG)
assert pad<F('3.3e-18')
# prior relative even half-sum margin independent across |m|<=3e-11.
assert F('4.185e-18')-pad>F('8.85e-19')
z=dict(scope='all-direction cap in true repaired w around frozen axis, original complete x, rest fixed',radius=str(rho),mass='3e-11',
 margin=str(F('4.185e-18')-pad),drift=str(pad),geom=sha256(geometry.read_bytes()).hexdigest())
print('full true repaired w chord cap',float(rho),'numerator pad',float(pad),'joint m/w margin',float(F('4.185e-18')-pad))
Path('e07_kl_wide_x_frozen_w_gate.json').write_text(json.dumps(z,indent=2)+'\n')
