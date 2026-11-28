from pathlib import Path
from hashlib import sha256
from mpmath import iv
from fractions import Fraction as F
import json
iv.dps=58
read=lambda v:iv.make_mpf(tuple(map(tuple,v)))
xx=json.loads(Path('e07_kl_wide_x_true_gauss3.json').read_text())
rr=json.loads(Path('e07_kl_wide_x_complete_r_radial_rule.json').read_text())
pp=json.loads(Path('e07_kl_wide_x_p_gaussian_one_node.json').read_text())
t=read(json.loads(Path('e07_kl_wide_x_macro_quiet_receiver.json').read_text())['wilson_cap_over_full'])
r=list(map(read,rr['weights'])); a=read(pp['multiplier'])
W=list(map(read,xx['weights']))
z=F(json.loads(Path('e07_kl_wide_x_macro_q8_trueD.json').read_text())['pstar_log_ratio_upper'])
Z=iv.mpf(z.numerator)/z.denominator
N=[];D=[]; pins={}
for i in range(3):
 ns=[];ds=[]
 for j in [-1,1]:
  p=Path(f'e07_kl_wide_x_macro_q8_pr_x{j:+d}.json' if i==1 else f'e07_kl_wide_x_macro_q8_pr_rad{i}_x{j:+d}.json')
  pins[p.name]=sha256(p.read_bytes()).hexdigest()
  v=json.loads(p.read_text()); rec=v['receipts']
  assert len(rec)==6 and {(s['r'],s['sign'])for s in rec}=={(u,y)for u in range(3)for y in (-1,1)}
  if i!=1:assert (v['xradial'],v['xaxis'])==(i,j)
  n=a*sum(r[s['r']]/2*(read(s['N'])-t*read(s['capN']))for s in rec)
  d=sum(r[s['r']]/2*(read(s['D'])-t*read(s['capD']))for s in rec)
  v0=read(v['N']);assert n.a<=v0.b and v0.a<=n.b
  ns.append(n);ds.append(d)
 N.append(ns);D.append(ds)
M=sum(w*sum(n)/2 for w,n in zip(W,N))
Dps=sum(w*sum(d)/2 for w,d in zip(W,D))
Dl=(Dps*(1-Z)).a;Dh=(Dps/(1-Z)).b
assert M.a>0 and Dl>0
V=(4900*M/Dh).a
print('all 6 physical x axial radial anchored N',N)
print('native exact axial x radial, p/r original exact, macro quiet ext: raw',M,'same true D',[Dl,Dh],'original repaired ratio>',V)
res=dict(scope='fully integrated true x/p/r radial at original BP8 AP m0, x angles only +/-color3, p/r only +/-color1, true physical quiet Q outside chord .001, greater exterior fixed, no full x angular',x_signed_raw=[[v._mpi_ for v in n]for n in N],signed_raw=M._mpi_,actual_D_bounds=[Dl._mpi_,Dh._mpi_],physical_repaired_lower=V._mpi_,pins=pins)
Path('e07_kl_wide_x_macro_q8_radial_join.json').write_text(json.dumps(res,indent=2)+'\n')
