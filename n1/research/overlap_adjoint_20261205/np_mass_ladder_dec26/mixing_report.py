"""Train/test raw proportionality diagnostics. Complex scalar is most permissive.
No physical fit or statistical inference."""
import numpy as np,json,itertools
import ladder as L
def unpack(x):return np.array(x['real'])+1j*np.array(x['imag'])
hold=[json.loads(x) for x in open('mixing_heldout_4initial.jsonl')];final=[json.loads(x) for x in open('anomaly_reweighted_4final.jsonl')];assert len(hold)==len(final)==4
z=np.load('joint_four_944831.npz',allow_pickle=False);A=z['Aev'][[q['cid'] for q in hold]];m=z['masses'];perm=np.array(list(itertools.permutations(range(4))))
F=np.array([[L.logpf(a,mm) for a in A] for mm in m]);F0=np.array([L.logpf(a,0) for a in A]);u=np.array([F[np.arange(4),p].sum() for p in perm]);w=np.exp(u-u.max());w/=w.sum()
H={k:np.array([[unpack(o[k]) for o in q['profiles']] for q in hold]) for k in ['JLambda','TLambda','derivative']}
new=np.array([o['is_new_offset'] for o in hold[0]['profiles']]);orig0=np.array([o['y']==[0,0,0,0] for o in hold[0]['profiles']])
def rr(s,d,c):return float(np.linalg.norm(s-c*d)/np.linalg.norm(s))
def fit(s,d):return np.vdot(d,s)/np.vdot(d,d)
def stats(s,t,d):
 s=s.ravel();t=t.ravel();d=d.ravel();sv=np.linalg.svd(np.column_stack([s,t]),compute_uv=False)
 c=fit(s,d);cR=c.real
 return dict(S_norm=float(np.linalg.norm(s)),T_norm=float(np.linalg.norm(t)),D_norm=float(np.linalg.norm(d)),rank_S_T=int(np.count_nonzero(sv>1e-12*sv[0])),singular_values=sv.tolist(),optimal_complex_c=[float(c.real),float(c.imag)],optimal_residual=rr(s,d,c),real_residual=rr(s,d,cR))
for i,r in enumerate(final):
 S=np.array([unpack(o['JLambda']) for o in r['profiles']]);D=np.array([unpack(o['derivative']) for o in r['profiles']]);mask=np.array([o['y']==[0,0,0,0] for o in r['profiles']]);s=S[mask].ravel();d=D[mask].ravel();c=fit(s,d)
 pr=np.array([sum(w[perm[:,i]==j]) for j in range(4)]);vr=pr*np.exp(F0-F[i]);vr/=vr.sum();hx={k:np.tensordot(vr,H[k],axes=(0,0)) for k in H};hs=hx['JLambda'];ht=hx['TLambda'];hd=hx['derivative']
 result=dict(rung=float(m[i]),train=stats(s,-s/2,d),heldout_final_same_states=rr(S[~mask].ravel(),D[~mask].ravel(),c),best_final_all=stats(S,-S/2,D),heldout_initial_old_offsets=rr(hs[~new].ravel(),hd[~new].ravel(),c),heldout_initial_new_offsets=rr(hs[new].ravel(),hd[new].ravel(),c),heldout_initial_all=rr(hs.ravel(),hd.ravel(),c),best_initial_all=stats(hs,ht,hd),best_initial_new=stats(hs[new],ht[new],hd[new]),normalized_reweight=vr.tolist())
 print(json.dumps(result),flush=True)
