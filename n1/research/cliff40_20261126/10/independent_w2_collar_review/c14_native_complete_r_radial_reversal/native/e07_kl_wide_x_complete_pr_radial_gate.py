from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from mpmath import iv
import json,sys
iv.dps=37
inp={}
def rd(p):
 p=Path(p);inp[p.name]=sha256(p.read_bytes()).hexdigest();return json.loads(p.read_text())
def v(x):return iv.make_mpf(tuple(tuple(t)for t in x))
def qf(a):
 a=F(a);return iv.mpf(a.numerator)/a.denominator
R=rd('e07_kl_wide_x_complete_r_radial_rule.json')
W=[v(x)for x in R['weights']]
A=v(R['p_a']);AX=v(R['p_ax'])
S=[]
for p in range(2):
 y=[]
 for j in range(3):
  d=rd(f'e07_kl_wide_x_directed_cofactor_fullr_{p*3+j}.json')
  assert d['scope'].endswith(f'p-index {p} r-index {j}, w fixed and m0; complete x')
  assert len(d['nodes'])==72
  z=v(d['even'])
  assert z.delta.b<iv.mpf('1e-38')
  y.append(z)
 S.append(sum(w*g for w,g in zip(W,y)))
assert all(x.a>0 for x in S)
p0=F('.0009'); p1=F('.00099')
x=lambda z:((1-z*z)/(1+z*z))**2
n=lambda z:(2*z/(1+z*z))**2*(1-z*z)/(1+z*z)
t=(AX-qf(x(p0))*A)/qf(x(p1)-x(p0))
new=(A-t)*S[0]/qf(n(p0))+t*S[1]/qf(n(p1))
assert new.a>iv.mpf('8e-18')
# Independently reproduce protective geometry and moving source/density guards.
D=Path('e07_kl_wide_x_fullr_actual_positive_pad.py')
Q={};exec(D.read_text(),Q)
assert Q['rough']<F('6.05e-18')
Jx=2+F('.115')*2/(1-2*F('.297'))
a=F('.004002')+F('2e-8')
assert Jx/(1-Jx*a)<3
Jx_gauss=2+F('.115')*F('1.06')/(1-F('.297')*F('1.06'))
assert Jx_gauss/(1-Jx_gauss*a)<F('2.22')
Lx_gauss=F('.297')+F('.470')**2*F('1.06')/(1-F('.297')*F('1.06'))
assert Lx_gauss+Jx_gauss*Jx_gauss*a/(1-Jx_gauss*a)<F('.68')
l=sum(12*d/(1-3*d)for d in (F('.004002'),F('.004002'),F('1.001e-6')))+7776*3*F('2e-8')/(1-3*F('2e-8'))
assert (1+2*F('.297'))**4/(1-l)<8
lower=new-qf(Q['rough'])
ratio=lower*4900/9
assert lower.a>iv.mpf('1.9e-18') and ratio.a>iv.mpf('1e-15')
data=dict(scope='m0 genuine full p/r radial integrals along aligned relative axes; actual r angular positive cone; prior quiet INNER caps 1e-9 and other actual opened geometries; not entire r S²',r_means_both_p=[x._mpi_ for x in S],complete_radial_frozen=new._mpi_,transport_cost=str(Q['rough']),complete_radial_opened_lower=lower._mpi_,same_law_repaired_ratio_lower=ratio._mpi_,inputs=inp,transport_sha=sha256(D.read_bytes()).hexdigest())
Path('e07_kl_wide_x_complete_pr_radial_gate.json').write_text(json.dumps(data,indent=2)+'\n')
print('directed full-r at p0,p1',S)
print('directed complete p/r raw frozen',new)
print('actual opened common lower',lower.a,'same-law ratio lower',ratio.a)
