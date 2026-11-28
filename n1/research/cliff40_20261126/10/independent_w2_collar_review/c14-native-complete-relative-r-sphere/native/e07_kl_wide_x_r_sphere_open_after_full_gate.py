from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from mpmath import iv
import sys,json
iv.dps=37
r=Path('e07_kl_wide_x_r_sphere_true_full_gate.json');r0=json.loads(r.read_text())
d=Path('e07_kl_wide_x_r_sphere_genuine_open_guard.py')
f=lambda a:iv.mpf(a.numerator)/a.denominator
z=lambda v:iv.make_mpf(tuple(tuple(x)for x in v))
g=z(r0['complete_sphere_raw'])
# All actual nonp or support shifts are original. Native large r/p/q
# link defects combine by max (site supports disjoint), plus .00000004.
A=F('.004002')+F('4e-8')
Jx=2+F('.115')*2/(1-2*F('.297'))
assert Jx/(1-Jx*A)<3
Tx=2+F('.115')*F('1.06')/(1-F('.297')*F('1.06'))
Lx=F('.297')+F('.470')**2*F('1.06')/(1-F('.297')*F('1.06'))
assert Tx/(1-Tx*A)<F('2.22') and Lx+Tx**2*A/(1-Tx*A)<F('.68')
l=sum(12*t/(1-3*t)for t in (F('.004002'),F('.004002'),F('1.001e-6')))+7776*3*F('4e-8')/(1-3*F('4e-8'))
assert (1+2*F('.297'))**4/(1-l)<8
res={}
for option in ('--wide-quiet','--inner-quiet'):
 sys.argv=[d.name,option]
 q={};exec(d.read_text(),q)
 pad=f(q['rough'])
 if g.a>pad:
  m=g-pad
  res[option]=dict(status='strict positive',pad=str(q['rough']),raw_lower=m.a._mpi_,repaired_ratio_lower=(m*4900/9).a._mpi_)
 elif g.b<-pad:
  m=g+pad
  res[option]=dict(status='strict negative',pad=str(q['rough']),raw_upper=m.b._mpi_,repaired_ratio_upper=(m*4900/9).b._mpi_)
 else:res[option]=dict(status='interval unresolved',pad=str(q['rough']))
 print(option,res[option])
out=dict(scope='same original m0, complete p/r/x Haar with all relative r angles; true rotating w and matched opened nonp as specified by quiet caps; no ambient claim',result=res,inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in (r,d)})
Path('e07_kl_wide_x_r_sphere_open_after_full_gate.json').write_text(json.dumps(out,indent=2)+'\n')
