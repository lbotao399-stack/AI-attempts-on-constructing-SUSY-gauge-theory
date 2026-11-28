from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
from mpmath import iv
iv.dps=55
def P(s):return Path(s)
def read(x):return iv.make_mpf(tuple(map(tuple,x)))
def f(x):return iv.mpf(x.numerator)/x.denominator
def before(name,end):
 s=P(name).read_text(); env={};exec(s[:s.index(end)],env);return env
aa=before('e07_kl_wide_x_true_gauss3.py','M=[m/bound[0]')
zz=before('e07_kl_wide_x_complete_r_radial_rule.py','M=[v/mom[0]') if False else None
s=P('e07_kl_wide_x_complete_r_radial_rule.py').read_text().replace("F('1e-6'); k=F('96e-6')","F('2.5e-7'); k=F('24e-6')")
e={};exec(s[:s.index('M=[v/mom[0]')],e)
wfull=aa['bound'][0]*iv.exp(-48)
wcap=2/iv.pi*iv.mpf('5e-10')*e['mom'][0]
t=wcap/wfull
assert t.a>0 and t.b<iv.mpf('3e-7')
small=P('e07_kl_wide_x_macro_quiet_joint.json')
big=P('e07_kl_wide_x_macro_quiet_FULL_joint.json')
def recap(p,rule):
 d=json.loads(p.read_text()); assert d['quiet']==[[0,0,0,1],0]
 weights=list(map(read,json.loads(P(rule).read_text())['weights']))
 assert {(x['radial'],x['angular']) for x in d['tape']}=={(i,j)for i in range(3)for j in range(12)} and len(d['tape'])==36
 N,D=[sum(weights[x['radial']]/24*sum(read(y[i])for y in x['pairs']) for x in d['tape'])for i in range(2)]
 for a,k in [(N,'rawN'),(D,'rawD')]:
  b=read(d[k]);assert a.a<=b.b and b.a<=a.b
 return N,D
N0,D0=recap(small,'e07_kl_wide_x_macro_quiet_radial.json')
N1,D1=recap(big,'e07_kl_wide_x_true_gauss3.json')
N=N1-t*N0;D=D1-t*D0
assert D.a>0
v=N/D
assert N.a>0 or N.b<0
print('native Wilson qcap/fullsphere',t)
print('quiet outer .001 complement uncut N,D,ratio',N,D,v)
print('quiet outer actual D/full D',D/D1)
out=dict(scope='physical quiet link U0(0,0,0,1) outside real chord .001 cap, entire Haar complement, AP beta8 m=0 at matched fixed native other controls; same numerator and denominator convention; no other exterior or ambient claim',wilson_cap_over_full=t._mpi_,rawN=N._mpi_,rawD=D._mpi_,ratio=v._mpi_,D_over_full=(D/D1)._mpi_,tape_pins={str(p):sha256(p.read_bytes()).hexdigest()for p in (small,big)})
P('e07_kl_wide_x_macro_quiet_receiver.json').write_text(json.dumps(out,indent=2)+'\n')
