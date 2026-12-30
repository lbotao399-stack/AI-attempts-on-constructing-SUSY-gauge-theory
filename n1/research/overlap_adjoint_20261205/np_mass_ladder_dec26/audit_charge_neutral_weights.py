"""Independent reconciliation of completed raw pair data and conditional massless weights."""
import json,zipfile,numpy as np
from decimal import Decimal,localcontext
path='larger_charge_neutral_input_34.npz'
with zipfile.ZipFile(path) as z:assert z.testzip() is None
with np.load(path,allow_pickle=False) as z:
 assert all(not z[k].dtype.hasobject for k in z.files)
 A=z['Aev'].copy();ids=z['config_ids'].copy();masses=z['masses'].copy()
q=[json.loads(l) for l in open('larger_charge_neutral_34.jsonl')];r=[json.loads(l) for l in open('larger_charge_neutral_reweighted.jsonl')];assert len(q)==2 and len(r)==2 and np.array_equal(ids,[x['cid'] for x in q])
keys=('B21','B12','B11','B22','neutral_mean_x','neutral_mean_y','neutral_fixed_connected','neutral_disconnected','neutral_full','JLambda','oldKS')
def un(x):return np.asarray(x['real'])+1j*np.asarray(x['imag'])
v={k:np.array([[un(o[k]) for o in e['profiles']] for e in q]) for k in keys}
assert len(q[0]['profiles'])==10 and all([(a['x'],a['y'],a['offset'])==(b['x'],b['y'],b['offset']) for a,b in zip(q[0]['profiles'],q[1]['profiles'])])
disc=v['neutral_mean_x'][..., :,None]*v['neutral_mean_y'][...,None,:]
assert np.max(abs(v['neutral_disconnected']-disc))<1e-24
assert np.max(abs(v['neutral_full']-v['neutral_fixed_connected']-disc))<1e-17
with localcontext() as c:
 c.prec=55
 def lp(a,m):
  m=Decimal(str(m));m2=m*m
  return sum((m2+(1-m2)*Decimal.from_float(float(s))).ln() for s in a)/4
 f0=[lp(a,0) for a in A];f=[[lp(a,m) for a in A]for m in masses]
 for j,e in enumerate(q):
  assert max(abs(float(f0[j]-f[i][j])-e['log_Pf0_Pfm'][i]) for i in range(len(masses)))<2e-10
 # Conditional unordered pair assignment with remaining .3 slot held fixed.
 lr=f[0][1]+f[1][0]-f[0][0]-f[1][1];p=1/(1+lr.exp());assign=[[p,1-p],[1-p,p]]
 print('independent Decimal swap logratio',str(lr),'identity probability',str(p))
 for i,e in enumerate(r):
  w=[assign[i][j]*(f0[j]-f[i][j]).exp() for j in (0,1)];den=sum(w);w=np.array([float(x/den) for x in w]);assert abs(float(den)-e['conditional_denominator'])<1e-15
  assert np.max(abs(w-e['normalized_massless_weights']))<2e-13
  V={k:w[0]*v[k][0]+w[1]*v[k][1] for k in keys}
  # independent closed-form covariance for two weighted states, not subtraction of tiny terms
  cov=w[0]*w[1]*(v['neutral_mean_x'][0]-v['neutral_mean_x'][1])[:,:,None]*(v['neutral_mean_y'][0]-v['neutral_mean_y'][1])[:,None,:]
  connected=V['neutral_fixed_connected']+cov
  for j,o in enumerate(e['profiles']):
   for k in keys:assert np.max(abs(V[k][j]-un(o[k])))<3e-15,(i,j,k)
   assert np.max(abs(cov[j]-un(o['neutral_covariance_local_means'])))<5e-25
   assert np.max(abs(connected[j]-un(o['neutral_two_state_connected'])))<3e-15
  assert abs(np.linalg.norm(cov)-e['neutral_covariance_local_means_norm'])<5e-25
  assert abs(np.linalg.norm(connected)-e['neutral_two_state_connected_norm'])<3e-15
  print('mass',masses[i],'Decimal-derived weights',w,'cov norm',np.linalg.norm(cov),'connected norm',np.linalg.norm(connected),'full norm',np.linalg.norm(V['neutral_full']))
print('PASS independent archive/Decimal spectral weights, all raw Wick full/disconnected, profile-level reweight, exact two-state covariance formula; no equilibrium inference')
