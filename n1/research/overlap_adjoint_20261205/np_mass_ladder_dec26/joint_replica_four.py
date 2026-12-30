"""Four positive masses, unchanged gauge target, joint toron transport."""
import numpy as np,itertools,json,time,argparse
from threadpoolctl import threadpool_limits
import bridge as B, ladder as L
from joint_toron_run import gauge_block
MASSES=np.array([.2,.3,.4,.8])
PERMS=np.array(list(itertools.permutations(range(4))))
def make(g,U,V,A,tag):
 P=g.all_faces(U);logs=np.array([B.logplaquette(p,v,6.) for p,v in zip(P,V)]);assert np.all(np.isfinite(logs))
 return dict(U=U,V=V,A=A,P=P,logs=logs,tag=tag)
def new_state(g,rng):
 h=np.array([1.50,.50,.90,.30])
 U=np.array([(np.cos(h[mu]/g.shape[mu])*B.I2+1j*np.sin(h[mu]/g.shape[mu])*B.S[2])@B.rand_r(rng,.00017) for x,mu in g.lkeys])
 V=np.array([B.I2.copy() for _ in g.pkeys]);q=np.array([B.haar(rng) for _ in g.sites]);qd=q.conj().transpose(0,2,1)
 U=np.array([q[g.idx[x]]@U[i]@qd[g.idx[g.nb(x,mu)]] for i,(x,mu) in enumerate(g.lkeys)])
 V=np.array([q[g.idx[x]]@V[i]@qd[g.idx[x]] for i,(x,_,_) in enumerate(g.pkeys)])
 with threadpool_limits(limits=2):A,gap,index=L.spectrum(g,U)
 assert gap>1/np.sqrt(2)-1e-10
 return make(g,U,V,A,3),gap,index
def pfmat(st):return np.array([[L.logpf(s['A'],m) for s in st] for m in MASSES])
def main():
 p=argparse.ArgumentParser();p.add_argument('--seed',type=int,default=944831);p.add_argument('--passes',type=int,default=2);p.add_argument('--steps',type=int,default=1000);p.add_argument('--swaps',type=int,default=15);a=p.parse_args()
 t=time.monotonic();g=B.Geometry((4,)*4);rng=np.random.default_rng(a.seed)
 with np.load('joint_replica_944827.npz',allow_pickle=False) as z:
  last=z['event_config_ids'][-1];assert list(last)==[11,9,10];old=[make(g,z['U'][i].copy(),z['Vaux'][i].copy(),z['Aev'][i].copy(),int(z['config_tags'][i])) for i in last]
 s,gap,index=new_state(g,rng);st=[old[0],s,old[1],old[2]]
 configs=[];history=[]
 def register(s):
  s['cid']=len(configs);configs.append({k:s[k].copy() for k in ('U','V','A')}|dict(tag=s['tag']))
 for s in st:register(s)
 def save():
  np.savez_compressed('joint_four_'+str(a.seed)+'.npz',U=np.array([s['U'] for s in configs]),Vaux=np.array([s['V'] for s in configs]),Aev=np.array([s['A'] for s in configs]),config_tags=np.array([s['tag'] for s in configs]),event_config_ids=np.array(history),masses=MASSES,shape=np.array([4]*4),beta=np.array([6.]),seed=np.array([a.seed]))
 def emit(e,**kw):
  ids=[s['cid'] for s in st];history.append(ids);print(json.dumps(dict(event=e,elapsed=time.monotonic()-t,config_ids=ids,tags=[s['tag'] for s in st],adjoint=[L.adj(g,s['U']) for s in st],min_A=[float(s['A'].min()) for s in st],lnpf=pfmat(st).tolist(),**kw)),flush=True);save()
 emit('init',new_flat_holonomy=[1.50,.50,.90,.30],new_Hgap=gap,new_index=index)
 for epoch in range(a.passes+1):
  for j in range(a.swaps):
   i=int(rng.integers(3));k=i+1;F=pfmat(st);lr=F[i,k]+F[k,i]-F[i,i]-F[k,k];lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
   if ok:st[i],st[k]=st[k],st[i]
   emit('swap',epoch=epoch,pair=[i,k],accepted=ok,logratio=float(lr),logu=lu)
  if epoch==a.passes:break
  F=pfmat(st);lp=np.array([F[np.arange(4),p].sum() for p in PERMS]);w=np.exp(lp-lp.max());w/=w.sum();p=PERMS[int(rng.choice(24,p=w))];st=[st[i] for i in p];emit('perm',epoch=epoch,assignment=p.tolist(),probs=w.tolist())
  for slot,m in enumerate(MASSES):
   s=st[slot];u,v,p,ll,ac,tr,axisac,axistr=gauge_block(g,s['U'],s['V'],s['P'],s['logs'],rng,6.,a.steps,.025,.25,'distributed')
   with threadpool_limits(limits=2):A,gap,index=L.spectrum(g,u)
   assert gap>1/np.sqrt(2)-1e-10
   lr=L.logpf(A,m)-L.logpf(s['A'],m);lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
   if ok:s=dict(U=u,V=v,P=p,logs=ll,A=A,tag=s['tag']);register(s);st[slot]=s
   emit('local',epoch=epoch,slot=slot,accepted=ok,logratio=float(lr),logu=lu,Hgap=gap,index=index,axis_accept=axisac,axis_trial=axistr,local_accept=ac,local_trial=tr)
if __name__=='__main__':main()
