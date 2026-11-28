from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from mpmath import iv
import json
iv.dps=55
read=lambda v:iv.make_mpf(tuple(tuple(z)for z in v))
paths=[Path(f'e07_kl_wide_x_macro_q8_pr_x{x:+d}.json')for x in (-1,1)]
D=[json.loads(p.read_text())for p in paths]
r=json.loads(Path('e07_kl_wide_x_complete_r_radial_rule.json').read_text())
p=json.loads(Path('e07_kl_wide_x_p_gaussian_one_node.json').read_text())
o=json.loads(Path('e07_kl_wide_x_macro_quiet_receiver.json').read_text())
t=read(o['wilson_cap_over_full']);w=list(map(read,r['weights']));b=read(p['multiplier'])
N=[];diag=[]
for d in D:
 assert len(d['receipts'])==6 and {(i['r'],i['sign'])for i in d['receipts']}=={(i,j)for i in range(3)for j in [-1,1]}
 n=b*sum(w[i['r']]/2*(read(i['N'])-t*read(i['capN']))for i in d['receipts'])
 z=read(d['N']);assert n.a<=z.b and z.a<=n.b
 N.append(n)
 z=sum(w[i['r']]/2*(read(i['D'])-t*read(i['capD']))for i in d['receipts']); assert z.a>0
 diag.append(z)
M=F(31,100);U=2+8/(1-2*M);small=F('.004002')
assert U*small<1
upper=(1+2*M)**8*(1+U*small)**12
assert upper<137
strong=Path('e07_kl_wide_x_macro_q8_trueD.json')
l=F(json.loads(strong.read_text())['pstar_log_ratio_upper']); assert l<F('.055')
l=iv.mpf(l.numerator)/l.denominator
Dl=[z*(1-l) for z in diag];Du=[z/(1-l)for z in diag]
assert all(z.a>iv.mpf('.92')for z in Dl)
assert all(z.b<iv.mpf('1.04')for z in Du)
avg=sum(N)/2
assert all(i.a>0 or i.b<0 for i in N)
assert avg.a>0 or avg.b<0
def wrepair_lower(z):return (z*4900/iv.mpf('1.04')).a if z.a>0 else (z*4900/iv.mpf('1.04')).b
print('signed raw strict branches and equal x weight',N,avg)
print('same original repaired ratio strict lower if positive, upper if negative, transport-bounded p-integrated D<1.04',*[wrepair_lower(z)for z in [*N,avg]])
o=dict(scope='N6 beta8 m0 conditional p/r full axial radial, equal two-sided x axial anchors at native middle x radius, full quiet Q outside .001; fixed w and other native coords; no full x/r sphere or mass interval',N=[n._mpi_ for n in N],N_avg=avg._mpi_,D_rigorous_upper='1.04',D_rigorous_lower='.92',D_transport_sha=sha256(strong.read_bytes()).hexdigest(),D_at_pstar_NOT_integrated=[z._mpi_ for z in diag],physical_repaired_signed_bounds=[wrepair_lower(z)._mpi_ for z in [*N,avg]],inputs={p.name:sha256(p.read_bytes()).hexdigest()for p in paths})
Path('e07_kl_wide_x_macro_q8_pr_join.json').write_text(json.dumps(o,indent=2)+'\n')
