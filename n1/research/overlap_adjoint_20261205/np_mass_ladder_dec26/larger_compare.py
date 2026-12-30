"""Audit both larger independent positive-mass archives and one actual mixed-rung swap."""
import numpy as np,json,zipfile
import bridge as B,ladder as L
runs=[]
for seed in (944861,944862):
 path='larger_'+str(seed)+'.npz';q=[json.loads(x) for x in open('larger_'+str(seed)+'.jsonl')];assert len(q)>=2
 with zipfile.ZipFile(path) as zz:assert zz.testzip() is None
 with np.load(path,allow_pickle=False) as z:
  assert all(not z[k].dtype.hasobject for k in z.files);U=z['U'].copy();V=z['Vaux'].copy();A=z['Aev'].copy();m=float(z['mass']);P=z['proposal_Aev'].copy();g=B.Geometry(tuple(z['shape']))
 assert len(U)==2
 for i in range(2):
  assert np.max(abs(np.array(L.adj(g,U[i]))-q[i]['adjoint']))<1e-12
  assert all(np.isfinite(B.logplaquette(p,v,6.)) for p,v in zip(g.all_faces(U[i]),V[i]))
 lr=L.logpf(P,m)-L.logpf(A[0],m);assert abs(lr-q[1]['logratio'])<1e-10;assert bool(q[1]['logu']<lr)==q[1]['accepted']
 assert np.array_equal(A[1],P if q[1]['accepted'] else A[0])
 if not q[1]['accepted']:assert np.array_equal(U[1],U[0]) and np.array_equal(V[1],V[0])
 r=q[-1];rr=None
 if r['event']=='reader':
  z1=np.array([np.array(p['JLambda']['real'])+1j*np.array(p['JLambda']['imag']) for p in r['profiles']]);z2=np.array([np.array(p['derivative']['real'])+1j*np.array(p['derivative']['imag']) for p in r['profiles']]);z3=np.array([np.array(p['oldKS']['real'])+1j*np.array(p['oldKS']['imag']) for p in r['profiles']]);mask=np.array([p['y']==[0,0,0,0] for p in r['profiles']]);fit=lambda s,d:np.vdot(d,s)/np.vdot(d,d);res=lambda s,d,c:np.linalg.norm(s-c*d)/np.linalg.norm(s);c=fit(z1[mask],z2[mask]);rr=dict(JLambda_norm=float(np.linalg.norm(z1)),derivative_norm=float(np.linalg.norm(z2)),oldKS_norm=float(np.linalg.norm(z3)),training_raw_c=[c.real,c.imag],training_residual=float(res(z1[mask],z2[mask],c)),heldout_residual=float(res(z1[~mask],z2[~mask],c)),best_all_residual=float(res(z1,z2,fit(z1,z2))))
 print(json.dumps(dict(event='audit',seed=seed,accepted=q[1]['accepted'],shape=list(map(int,g.shape)),mass=m,readers=rr)),flush=True)
 runs.append(dict(seed=seed,U=U[-1],V=V[-1],A=A[-1],m=m,reader=r if r['event']=='reader' else None))
m=np.array([r['m'] for r in runs]);F=np.array([[L.logpf(r['A'],mm) for r in runs] for mm in m]);F0=np.array([L.logpf(r['A'],0) for r in runs]);lr=F[0,1]+F[1,0]-F[0,0]-F[1,1];rng=np.random.default_rng(944863);lu=float(np.log(rng.uniform()));ok=bool(lu<lr);ids=[1,0] if ok else [0,1]
np.savez_compressed('larger_exchange_944863.npz',U=np.array([r['U'] for r in runs]),Vaux=np.array([r['V'] for r in runs]),Aev=np.array([r['A'] for r in runs]),config_seeds=np.array([r['seed'] for r in runs]),event_config_ids=np.array([[0,1],ids]),masses=m,seed=944863,shape=[4,4,4,6],beta=6.)
p0=1/(1+np.exp(lr));assign=np.array([[p0,1-p0],[1-p0,p0]])
out=dict(event='actual_exchange',seed=944863,masses=m.tolist(),logratio=float(lr),logu=lu,accepted=ok,after_config_ids=ids,assignment_prob=assign.tolist())
if all(r['reader'] is not None for r in runs):
 C={key:np.array([[np.array(p[key]['real'])+1j*np.array(p[key]['imag']) for p in r['reader']['profiles']] for r in runs]) for key in ('JLambda','derivative','oldKS')}
 cond=[]
 for i,mm in enumerate(m):
  d=assign[i]*np.exp(F0-F[i]);w=d/d.sum();v={k:np.tensordot(w,C[k],axes=(0,0)) for k in C};J=v['JLambda'].ravel();D=v['derivative'].ravel();cond.append(dict(mass=mm,conditional_denominator=float(d.sum()),normalized_weights=w.tolist(),JLambda_norm=float(np.linalg.norm(J)),derivative_norm=float(np.linalg.norm(D)),oldKS_norm=float(np.linalg.norm(v['oldKS'])),cosine=float(abs(np.vdot(J,D))/(np.linalg.norm(J)*np.linalg.norm(D)))))
 out['conditional_reweight']=cond
print(json.dumps(out),flush=True)
