import json,numpy as np,protected_fierz as F
u=lambda x:np.array(x['real'])+1j*np.array(x['imag'])
def f(q,kind):
 out=[]
 for p in q['profiles']:
  aa=np.einsum('mi,ij,mj->',F.BAX,u(p['neutral_full']),F.BAX);cross=np.einsum('mi,ij,mj->',F.BAX,u(p['neutral_fixed_connected']),F.BAX)
  ms=-(u(p['B21'])+u(p['B12']))/2;local=np.einsum('mi,ij,mj->',F.BAX,u(p['neutral_disconnected']),F.BAX)
  assert abs(aa-cross-local)<1e-17
  ax=F.BAX@u(p['neutral_mean_x']);ay=F.BAX@u(p['neutral_mean_y']);meanproduct=ax@ay
  out.append(dict(AA=aa,M=ms,Ffull=aa+4*ms,Fcross=cross+4*ms,local=local,meanproduct=meanproduct,F_connected=aa-meanproduct+4*ms))
 sums={k:sum(x[k]for x in out)for k in out[0]};sums['ratio_full']=-sums['AA']/(4*sums['M']);sums['ratio_connected']=-(sums['AA']-sums['meanproduct'])/(4*sums['M']);sums['axial_covariance']=sums['local']-sums['meanproduct']
 print(json.dumps(dict(label=kind,aggregate={k:F.A.fmt(v) for k,v in sums.items()},profile_Ffull=[F.A.fmt(x['Ffull'])for x in out])),flush=True)
for q in map(json.loads,open('larger_charge_neutral_34.jsonl')):f(q,'actual cid'+str(q['cid']))
f(json.loads(open('larger_charge_neutral_944868.jsonl').readline()),'actual seed944868')
for q in map(json.loads,open('larger_charge_neutral_reweighted.jsonl')):f(q,'conditional pair mass '+str(q['mass']))
for q in map(json.loads,open('flat_charge_neutral_baseline.jsonl')):f(q,q['name'])
