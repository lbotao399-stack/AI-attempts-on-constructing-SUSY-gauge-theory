from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json,sys
ID='native_ratio3_pre_berezin_canonical_mI_over_Z0'
def bind(p):return sha256(Path(p).read_bytes()).hexdigest()
def check_replay(row):
 p=Path(row['path']);assert p.is_file() and bind(p)==row['sha256']
def lookup(obj,*keys):
 for k in keys:obj=obj[k]
 return obj
def inv(t):
 a,b=map(F,t);assert a<=b;return a,b
def mul(a,b):
 t=[x*y for x in a for y in b];return min(t),max(t)
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def div(a,b):
 assert b[0]>0;return mul(a,(1/b[1],1/b[0]))
def check(d):
 assert d.get('observable')==ID, 'not canonical coarse mass ratio'
 assert d.get('law')=='original_full_compact_gauge_and_tag_given_V_identity', 'conditional/fixed/sliced law cannot be used'
 assert d.get('normalization')=='common_pre_retained_Berezin_same_body', 'wrong or separate normalization'
 assert d.get('mass_path')in('fixed_beta','declared_total_coupling_curve')
 assert d.get('proof_scope')in('whole_finite_bracket','all_admitted_cutoffs_and_steps')
 for label in ('D','H','Dprime','Hprime','AP_extraction','box_domain','mass_path'):
  check_replay(lookup(d,'proofs',label))
 I=d['exact_interval_enclosures'];D=inv(I['D_body']); Z=inv(I['Z0'])
 assert D[0]>0 and Z[0]>0
 dR=div(sub(mul(inv(I['mI_prime']),Z),mul(inv(I['mI']),inv(I['Z0_prime']))),mul(Z,Z))
 dR=sub(dR,inv(I['mass_target_prime']))
 lo,hi=inv(I['F_mass_endpoints_low']),inv(I['F_mass_endpoints_high'])
 assert lo[1]<0<hi[0] and dR[0]>0, 'no finite monotone bracket'
 if d['proof_scope']=='whole_finite_bracket':return dict(grade='finite same-law transversality only',lambda_interval=list(map(str,dR)))
 for tag in ('uniform_family','coupling_target','joint_map_derivatives','common_graph_boundary','closure_locality'):
  check_replay(lookup(d,'proofs',tag))
 z=d['uniform_bounds']
 lam,b,A,B,L=map(F,[z[k]for k in ('lambda_lower','d_m_y_upper','d_y_mass_upper','d_y_y_upper','graph_Lip')])
 assert min(b,A,B,L)>=0 and 0<lam<=dR[0]
 tau=lam-L*b
 assert tau>1 and (A+L*B)/tau<=L, 'no uniform backward graph contraction in this chart'
 assert inv(z['all_graph_low_endpoint'])[1]<0<inv(z['all_graph_high_endpoint'])[0]
 assert F(0)<=F(z['irrelevant_remainder_theta'])<1
 return dict(grade='arithmetic uniform graph gate only; underlying proof artifacts still require substantive replay',eta=str(tau),contraction=str(1/tau),next_graph_lipschitz=str((A+L*B)/tau))
if __name__=='__main__':
 if len(sys.argv)==2:print(json.dumps(check(json.loads(Path(sys.argv[1]).read_text())),indent=2))
 else:
  P=[]
  for p in ('e07_kl_paired_quiet_cap_restore_gate.json','e07_kl_paired_quiet_split_mass_tangent_row_4.json','e07_kl_c14_rg_mass_transversality_check.json'):
   d=json.loads(Path(p).read_text())
   try:check(d)
   except AssertionError as e:
    print('REJECT as RG receipt',p,'reason:',str(e))
    P.append([p,bind(p),str(e)])
   else:raise ValueError('finite lookalike incorrectly accepted')
  Path('e07_kl_c14_rg_iteration_rejections.json').write_text(json.dumps(dict(rejections=P,scope='real artifacts are not exchangeable; arithmetic schema no theorem claim'),indent=2)+'\n')
