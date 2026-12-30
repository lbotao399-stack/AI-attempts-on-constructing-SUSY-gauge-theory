"""Conditional exact two-assignment massless reweight of archived paired source readers."""
import numpy as np,json,ladder as L
q=[json.loads(x) for x in open('larger_charge_neutral_34.jsonl')];assert len(q)==2
z=np.load('larger_charge_neutral_input_34.npz',allow_pickle=False);assert np.array_equal(z['config_ids'],[q[0]['cid'],q[1]['cid']]);A=z['Aev'];m=np.array([.2,.25]);F=np.array([[L.logpf(a,mm) for a in A] for mm in m]);F0=np.array([L.logpf(a,0) for a in A]);lr=F[0,1]+F[1,0]-F[0,0]-F[1,1];p=1/(1+np.exp(lr));w=np.array([[p,1-p],[1-p,p]])
keys=('B21','B12','B11','B22','neutral_mean_x','neutral_mean_y','neutral_fixed_connected','neutral_disconnected','neutral_full','JLambda','oldKS')
un=lambda x:np.array(x['real'])+1j*np.array(x['imag']);fmt=lambda x:dict(real=np.asarray(x).real.tolist(),imag=np.asarray(x).imag.tolist())
v={k:np.array([[un(o[k]) for o in r['profiles']] for r in q]) for k in keys}
for i,mm in enumerate(m):
 d=w[i]*np.exp(F0-F[i]);wt=d/d.sum();V={k:np.tensordot(wt,v[k],axes=(0,0)) for k in keys}
 disc=V['neutral_mean_x'][:,:,None]*V['neutral_mean_y'][:,None,:];N=V['neutral_full']-disc;cov=V['neutral_disconnected']-disc
 assert np.max(abs(N-(V['neutral_fixed_connected']+cov)))<1e-12
 print(json.dumps(dict(mass=mm,conditional_assignment=w[i].tolist(),normalized_massless_weights=wt.tolist(),conditional_denominator=float(d.sum()),B21_norm=float(np.linalg.norm(V['B21'])),B12_norm=float(np.linalg.norm(V['B12'])),B11_norm=float(np.linalg.norm(V['B11'])),B22_norm=float(np.linalg.norm(V['B22'])),neutral_full_norm=float(np.linalg.norm(V['neutral_full'])),neutral_fixed_connected_norm=float(np.linalg.norm(V['neutral_fixed_connected'])),neutral_two_state_connected_norm=float(np.linalg.norm(N)),neutral_covariance_local_means_norm=float(np.linalg.norm(cov)),JLambda_norm=float(np.linalg.norm(V['JLambda'])),oldKS_norm=float(np.linalg.norm(V['oldKS'])),profiles=[{**{k:q[0]['profiles'][j][k] for k in ('x','y','offset')},**{k:fmt(V[k][j]) for k in keys},'neutral_two_state_connected':fmt(N[j]),'neutral_covariance_local_means':fmt(cov[j])} for j in range(len(q[0]['profiles']))])),flush=True)
