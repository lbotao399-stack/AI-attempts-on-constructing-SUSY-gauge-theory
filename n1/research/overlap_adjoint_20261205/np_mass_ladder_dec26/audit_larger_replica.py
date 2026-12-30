"""Independent replay of atomic larger replica archive, including rejected candidate spectra."""
import sys,json,zipfile,itertools,numpy as np
import bridge as B,ladder as L
prefix=sys.argv[1] if len(sys.argv)>1 else 'larger_replica_944865'
with zipfile.ZipFile(prefix+'.npz') as z:assert z.testzip() is None
with np.load(prefix+'.npz',allow_pickle=False) as z:
 assert all(not z[k].dtype.hasobject for k in z.files);d={k:z[k].copy() for k in z.files}
q=[json.loads(l) for l in open(prefix+'.jsonl') if l.strip()];assert len(q)<=len(d['event_config_ids']);assert len(d['event_config_ids'])-len(q)<=1
g=B.Geometry(tuple(d['shape']));m=d['masses'];U=d['U'];V=d['Vaux'];A=d['Aev'];tags=d['config_tags'];ids=d['event_config_ids'][:len(q)];pids=d['event_proposal_ids'][:len(q)];P=d['proposal_U'];PV=d['proposal_Vaux'];PA=d['proposal_Aev'];po=d['proposal_old_ids'];ps=d['proposal_slots']
F=np.array([[L.logpf(a,mm) for a in A] for mm in m]);FP=np.array([[L.logpf(a,mm) for a in PA] for mm in m])
h=np.array([L.adj(g,u) for u in U]);hp=np.array([L.adj(g,u) for u in P]);pp=[]
for u,v in list(zip(U,V))+list(zip(P,PV)):
 p=g.all_faces(u);assert all(np.isfinite(B.logplaquette(a,b,6.)) for a,b in zip(p,v));pp.append(max(np.linalg.norm(a-B.I2,2) for a in p))
perm=np.array(list(itertools.permutations(range(len(m)))))
for i,(e,row,pid) in enumerate(zip(q,ids,pids)):
 assert np.array_equal(row,e['config_ids']) and np.array_equal(tags[row],e['tags']) and pid==e['proposal_id']
 assert np.max(abs(F[:,row]-np.array(e['lnpf'])))<1e-10 and np.max(abs(h[row]-np.array(e['adjoint'])))<1e-12
 assert np.max(abs(A[row].min(axis=1)-e['min_A']))<1e-12
 if not i:continue
 last=ids[i-1].copy()
 if e['event']=='swap':
  a,b=e['pair'];lr=F[a,last[b]]+F[b,last[a]]-F[a,last[a]]-F[b,last[b]];assert abs(lr-e['logratio'])<1e-10 and (e['logu']<lr)==e['accepted']
  if e['accepted']:last[a],last[b]=last[b],last[a]
  assert np.array_equal(last,row) and pid==-1
 elif e['event']=='perm':
  f=np.array([F[np.arange(len(m)),last[p]].sum() for p in perm]);pr=np.exp(f-f.max());pr/=pr.sum()
  assert np.max(abs(pr-e['probs']))<1e-12 and np.array_equal(last[np.array(e['assignment'])],row) and pid==-1
 elif e['event']=='local':
  a=e['slot'];assert pid>=0 and po[pid]==last[a] and ps[pid]==a
  assert np.array_equal(last[np.arange(len(m))!=a],row[np.arange(len(m))!=a])
  assert tags[last[a]]==tags[row[a]];lr=FP[a,pid]-F[a,last[a]]
  assert abs(lr-e['logratio'])<1e-10 and (e['logu']<lr)==e['accepted']
  assert np.max(abs(hp[pid]-np.array(e['candidate_adjoint'])))<1e-12 and abs(PA[pid].min()-e['candidate_min_A'])<1e-12
  assert abs(pp[len(U)+pid]-e['candidate_plaquette_chord'])<1e-12
  if e['accepted']:assert np.array_equal(U[row[a]],P[pid]) and np.array_equal(V[row[a]],PV[pid]) and np.array_equal(A[row[a]],PA[pid])
  else:assert np.array_equal(row,last)
 else:raise AssertionError(e['event'])
print('PASS audited prefix',len(q),'events,',len(U),'unique accepted configurations,',len(P),'all proposed states; CRC, numeric nonpickle, support, actual logPf and swap/perm/local decisions, rejected repeats')
