"""Exact conditional replica assignment reweight on one final state set; no equilibrium."""
import json,itertools,numpy as np
import ladder as L
q=[json.loads(x) for x in open('anomaly_readers_4final.jsonl')];assert len(q)==4
z=np.load('joint_four_944831.npz',allow_pickle=False);ids=[x['id'] for x in q];A=z['Aev'][ids];m=z['masses'];P=np.array(list(itertools.permutations(range(4))))
F=np.array([[L.logpf(a,mm) for a in A] for mm in m]);F0=np.array([L.logpf(a,0) for a in A]);u=np.array([F[np.arange(4),p].sum() for p in P]);w=np.exp(u-u.max());w/=w.sum()
keys=('JLambda','derivative','B21','oldKS')
unpack=lambda v:np.array(v['real'])+1j*np.array(v['imag'])
arr={k:np.array([[unpack(o[k]) for o in x['profiles']] for x in q]) for k in keys}
def fmt(x):return dict(real=np.asarray(x).real.tolist(),imag=np.asarray(x).imag.tolist())
for i,mass in enumerate(m):
 probs=np.array([sum(w[P[:,i]==j]) for j in range(4)]);R=np.exp(F0-F[i]);d=probs@R;weights=probs*R/d
 v={k:np.tensordot(weights,arr[k],axes=(0,0)) for k in keys}
 N=v['JLambda'].ravel();D=v['derivative'].ravel();K=v['oldKS'].ravel()
 print(json.dumps(dict(rung=float(mass),conditional_assignment=probs.tolist(),log_Pf0_Pfm=(F0-F[i]).tolist(),conditional_denominator=float(d),normalized_reweight=weights.tolist(),JLambda_norm=float(np.linalg.norm(N)),derivative_norm=float(np.linalg.norm(D)),oldKS_norm=float(np.linalg.norm(K)),JLambda_derivative_abs_cosine=float(abs(np.vdot(D,N))/(np.linalg.norm(D)*np.linalg.norm(N))),raw_norm_ratio=float(np.linalg.norm(N)/np.linalg.norm(D)),profiles=[{**{k:q[0]['profiles'][j][k] for k in ('y','x','offset')},**{k:fmt(v[k][j]) for k in keys}} for j in range(len(q[0]['profiles']))])),flush=True)
