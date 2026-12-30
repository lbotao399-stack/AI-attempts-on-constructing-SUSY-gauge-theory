"""Replay finite trajectory ledgers: no spectral recertification or equilibrium assertion."""
import json,zipfile,numpy as np
import bridge as B
import ladder as L
from itertools import permutations
p='joint_replica_944827.npz';log='joint_replica_944827.jsonl'
with zipfile.ZipFile(p) as z:assert z.testzip() is None
with np.load(p,allow_pickle=False) as z:
 assert all(not z[k].dtype.hasobject for k in z.files); A=z['Aev'].copy();U=z['U'].copy();V=z['Vaux'].copy();tags=z['config_tags'].copy();ids=z['event_config_ids'].copy();m=z['masses'].copy()
events=[x for x in map(json.loads,open(log)) if x['event'] not in ('reader','reader_skip')]
assert len(events)==len(ids)
F=np.array([[L.logpf(v,mass) for v in A] for mass in m]);G=B.Geometry((4,)*4)
hol=np.array([L.adj(G,x) for x in U])
for v,w in zip(U,V):
 P=G.all_faces(v);assert all(np.isfinite(B.logplaquette(pp,ww,6)) for pp,ww in zip(P,w))
for i,(e,row) in enumerate(zip(events,ids)):
 assert np.array_equal(row,e['config_ids']) and np.array_equal(tags[row],e['tags'])
 assert np.max(abs(F[:,row]-np.array(e['lnpf'])))<1e-10
 assert np.max(abs(hol[row]-np.array(e['adjoint'])))<1e-12
 assert np.max(abs(A[row].min(axis=1)-e['min_A']))<1e-12
 if i==0:continue
 last=ids[i-1].copy()
 if e['event']=='swap':
  a,b=e['pair'];lr=F[a,last[b]]+F[b,last[a]]-F[a,last[a]]-F[b,last[b]]
  assert abs(lr-e['logratio'])<1e-10
  assert (e['logu']<lr)==e['accepted']
  if e['accepted']:last[a],last[b]=last[b],last[a]
  assert np.array_equal(last,row)
 elif e['event']=='perm':
  pp=np.array(list(permutations(range(3))));f=np.array([sum(F[j,last[p[j]]] for j in range(3)) for p in pp]);pr=np.exp(f-f.max());pr/=pr.sum();assert np.max(abs(pr-e['probs']))<1e-12
  assert np.array_equal(last[np.array(e['assignment'])],row)
 elif e['event']=='local':
  a=e['slot'];assert np.array_equal(last[np.arange(3)!=a],row[np.arange(3)!=a])
  assert tags[last[a]]==tags[row[a]]
  assert bool(last[a]!=row[a])==e['accepted']
  if e['accepted']:assert abs(F[a,row[a]]-F[a,last[a]]-e['logratio'])<1e-10
  assert (e['logu']<e['logratio'])==e['accepted']
 else:raise AssertionError(e['event'])
print('PASS ledger mapping, CRC, nonpickle, support, spectra-to-logpf, exchange/heatbath and accepted local log ratios',len(events),'events',len(A),'unique states')
