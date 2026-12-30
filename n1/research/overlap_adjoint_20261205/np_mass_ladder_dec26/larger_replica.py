"""Actual continued 4^3×6, three positive masses, exact deterministic replica exchange.
Every local proposal and repeated accepted configuration retained; checkpoint after event.
"""
import numpy as np,itertools,time,json,argparse,os
from threadpoolctl import threadpool_limits
import bridge as B, ladder as L
from larger_bridge import flat_start,flat_spectrum
from joint_toron_run import gauge_block
MASSES=np.array([.2,.25,.3]);ANGLES=(.15,.20,.25);PERMS=np.array(list(itertools.permutations(range(3))))
def make(g,U,V,A,tag):
 P=g.all_faces(U);logs=np.array([B.logplaquette(p,v,6.) for p,v in zip(P,V)]);assert np.all(np.isfinite(logs))
 return dict(U=U,V=V,A=A,P=P,logs=logs,tag=tag)
def main():
 p=argparse.ArgumentParser();p.add_argument('--seed',type=int,default=944865);p.add_argument('--passes',type=int,default=2);p.add_argument('--steps',type=int,default=1000);p.add_argument('--swaps',type=int,default=10);p.add_argument('--resume');a=p.parse_args();rng=np.random.default_rng(a.seed);t=time.monotonic();g=B.Geometry((4,4,4,6))
 if a.resume:
  with np.load(a.resume,allow_pickle=False) as z:
   assert np.array_equal(z['masses'],MASSES) and tuple(z['shape'])==g.shape
   ids=z['event_config_ids'][-1]
   st=[make(g,z['U'][i].copy(),z['Vaux'][i].copy(),z['Aev'][i].copy(),int(z['config_tags'][i])) for i in ids]
   assert a.seed!=int(z['seed'])
  source=dict(resume_archive=a.resume,resume_event_ids=ids.tolist())
 else:
  with np.load('larger_exchange_944863.npz',allow_pickle=False) as z:
   ids=z['event_config_ids'][-1];assert list(ids)==[1,0] # prior masses .3,.2 -> first slot desired .2 uses config0
   old=[make(g,z['U'][i].copy(),z['Vaux'][i].copy(),z['Aev'][i].copy(),i) for i in (0,1)]
  h=np.array([.40,1.00,.50,.80]);U,V,P,logs=flat_start(g,h,rng);A=flat_spectrum(g.shape,h);assert A.min()>1e-6
  st=[old[0],dict(U=U,V=V,P=P,logs=logs,A=A,tag=2),old[1]]
  source=dict(new_flat_holonomy=h.tolist(),prior_exchange='944863 accepted; tag0 in .2, tag1 in .3')
 cfg=[];props=[];hist=[];event_pid=[]
 def register(x):
  x['cid']=len(cfg);cfg.append({k:x[k].copy() for k in ('U','V','A')}|dict(tag=x['tag']))
 for x in st:register(x)
 def F():return np.array([[L.logpf(s['A'],m) for s in st] for m in MASSES])
 def save():
  path='larger_replica_'+str(a.seed)+'.npz';temp=path+'.tmp.npz'
  np.savez_compressed(temp,U=np.array([s['U'] for s in cfg]),Vaux=np.array([s['V'] for s in cfg]),Aev=np.array([s['A'] for s in cfg]),config_tags=np.array([s['tag'] for s in cfg]),event_config_ids=np.array(hist),event_proposal_ids=np.array(event_pid),proposal_U=np.array([s['U'] for s in props]),proposal_Vaux=np.array([s['V'] for s in props]),proposal_Aev=np.array([s['A'] for s in props]),proposal_old_ids=np.array([s['old'] for s in props]),proposal_slots=np.array([s['slot'] for s in props]),masses=MASSES,angles=np.array(ANGLES),shape=np.array(g.shape),seed=a.seed,beta=6.)
  os.replace(temp,path)
 def emit(e,pid=-1,**kw):
  ids=[s['cid'] for s in st];hist.append(ids);event_pid.append(pid);save()
  print(json.dumps(dict(event=e,elapsed=time.monotonic()-t,config_ids=ids,tags=[s['tag'] for s in st],adjoint=[L.adj(g,s['U']) for s in st],min_A=[float(s['A'].min()) for s in st],lnpf=F().tolist(),proposal_id=pid,**kw)),flush=True)
 emit('init',**source)
 for epoch in range(a.passes+1):
  for j in range(a.swaps):
   i=int(rng.integers(2));k=i+1;f=F();lr=f[i,k]+f[k,i]-f[i,i]-f[k,k];lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
   if ok:st[i],st[k]=st[k],st[i]
   emit('swap',epoch=epoch,pair=[i,k],accepted=ok,logratio=float(lr),logu=lu)
  if epoch==a.passes:break
  f=F();lp=np.array([f[np.arange(3),p].sum() for p in PERMS]);w=np.exp(lp-lp.max());w/=w.sum();p=PERMS[int(rng.choice(6,p=w))];st=[st[i] for i in p];emit('perm',epoch=epoch,assignment=p.tolist(),probs=w.tolist())
  for slot,m in enumerate(MASSES):
   s=st[slot];u,v,p,ll,ac,tr,axisac,axistr=gauge_block(g,s['U'],s['V'],s['P'],s['logs'],rng,6.,a.steps,.03,ANGLES[slot],'distributed')
   with threadpool_limits(limits=2):A,gap,index=L.spectrum(g,u)
   assert gap>1/np.sqrt(2)-1e-10
   pid=len(props);props.append(dict(U=u.copy(),V=v.copy(),A=A.copy(),old=s['cid'],slot=slot))
   lr=L.logpf(A,m)-L.logpf(s['A'],m);lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
   if ok:s=dict(U=u,V=v,P=p,logs=ll,A=A,tag=s['tag']);register(s);st[slot]=s
   emit('local',pid=pid,epoch=epoch,slot=slot,accepted=ok,logratio=float(lr),logu=lu,Hgap=gap,index=index,axis_accept=axisac,axis_trial=axistr,local_accept=ac,local_trial=tr,candidate_adjoint=L.adj(g,u),candidate_min_A=float(A.min()),candidate_plaquette_chord=float(max(np.linalg.norm(q-B.I2,2) for q in p)))
if __name__=='__main__':main()
