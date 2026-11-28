from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from mpmath import iv
import json
iv.dps=58
read=lambda z:iv.make_mpf(tuple(tuple(x)for x in z))
P=lambda n:json.loads(Path(n).read_text())
pr=tuple(Path(f'e07_kl_wide_x_macro_q8_pr_equator{i}.json')for i in range(6))
rr=list(map(read,P('e07_kl_wide_x_complete_r_radial_rule.json')['weights']))
p=read(P('e07_kl_wide_x_p_gaussian_one_node.json')['multiplier'])
t=read(P('e07_kl_wide_x_macro_quiet_receiver.json')['wilson_cap_over_full'])
ln=F(P('e07_kl_wide_x_macro_q8_trueD.json')['pstar_log_ratio_upper']);l=iv.mpf(ln.numerator)/ln.denominator
v=[]
for i,q in enumerate(pr):
 d=json.loads(q.read_text());assert d['xaz']==i and d['xradial']==1
 r=d['receipts'];assert {(x['r'],x['sign'])for x in r}=={(j,s)for j in range(3)for s in (-1,1)} and len(r)==6
 N=sum(rr[x['r']]/2*(read(x['N'])-t*read(x['capN']))for x in r)
 D=sum(rr[x['r']]/2*(read(x['D'])-t*read(x['capD']))for x in r)
 assert D.a>0
 v.append((N,D))
N=p*sum(z[0]for z in v)/6
D=sum(z[1]for z in v)/6
lo=(D*(1-l)).a;hi=(D/(1-l)).b
assert lo>0
assert N.a>0 or N.b<0
R=4900*N/hi
sig='positive' if N.a>0 else 'negative'
b=R.a if N.a>0 else R.b
print('honest equatorial azimuth Haar at genuine x radial anchor; p multiplier only after joining 6 nodes',sig,N,'D∈',lo,hi,'ordered repaired strict sign bound',b)
Path('e07_kl_wide_x_macro_q8_equator_join.json').write_text(json.dumps(dict(scope='entire continuous equatorial azimuth of original x at anchored middle radial, independently exact p/r radial and actual Q exterior outside .001, m=0 only, not full sphere or nonzero polar band',N=N._mpi_,D_bounds=[lo._mpi_,hi._mpi_],repair_ordered_bound=b._mpi_,sign=sig,pins={x.name:sha256(x.read_bytes()).hexdigest()for x in pr}),indent=2)+'\n')
