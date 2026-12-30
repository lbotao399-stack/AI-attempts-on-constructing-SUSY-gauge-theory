"""Three masses, joint U,V toron transport, new third overdispersed geometry.
Repeat archive is compressed by actual unique config points, not dropped samples.
No stationary claim. """
import numpy as np,itertools,json,time, argparse
from threadpoolctl import threadpool_limits
import bridge as B
import ladder as L
import replica_exchange as E
from joint_toron_run import gauge_block
from readers import k_s
def new_state(g,rng,tag):
    h=np.array([.90,1.10,1.30,1.20])
    U=np.array([(np.cos(h[mu]/g.shape[mu])*B.I2+1j*np.sin(h[mu]/g.shape[mu])*B.S[2])@B.rand_r(rng,.00017) for x,mu in g.lkeys])
    V=np.array([B.I2.copy() for _ in g.pkeys])
    frames=np.array([B.haar(rng) for _ in g.sites]);fd=frames.conj().transpose(0,2,1)
    U=np.array([frames[g.idx[x]]@U[i]@fd[g.idx[g.nb(x,mu)]] for i,(x,mu) in enumerate(g.lkeys)])
    V=np.array([frames[g.idx[x]]@V[i]@fd[g.idx[x]] for i,(x,_,_) in enumerate(g.pkeys)])
    P=g.all_faces(U);logs=np.array([B.logplaquette(p,v,6.) for p,v in zip(P,V)]);assert np.all(np.isfinite(logs))
    with threadpool_limits(limits=2):A,gap,index=L.spectrum(g,U)
    assert gap>.7
    return dict(U=U,V=V,A=A,P=P,logs=logs,tag=tag,Hgap=gap,index=index)
def main():
  ap=argparse.ArgumentParser();ap.add_argument('--seed',type=int,default=944827);ap.add_argument('--passes',type=int,default=3);ap.add_argument('--steps',type=int,default=1200);ap.add_argument('--swaps',type=int,default=8);a=ap.parse_args()
  t=time.monotonic();rng=np.random.default_rng(a.seed);g=B.Geometry((4,)*4)
  st=[E.load('ladder_36102.npz',-1,0,g),E.load('joint_toron_812946.npz',-1,1,g),new_state(g,rng,2)]
  configs=[];history=[]
  def register(s):
    s['cid']=len(configs);configs.append({k:s[k].copy() for k in ('U','V','A')}|dict(tag=s['tag']))
  for s in st:register(s)
  def save():
    np.savez_compressed('joint_replica_'+str(a.seed)+'.npz',U=np.array([s['U'] for s in configs]),Vaux=np.array([s['V'] for s in configs]),Aev=np.array([s['A'] for s in configs]),config_tags=np.array([s['tag'] for s in configs]),event_config_ids=np.array(history),masses=E.MASSES,shape=np.array([4]*4),beta=np.array([6.]),seed=np.array([a.seed]))
  def emit(ev,**kw):
    ids=[s['cid'] for s in st];history.append(ids)
    print(json.dumps(dict(event=ev,elapsed=time.monotonic()-t,config_ids=ids,**kw,**E.mark(st,g))),flush=True)
    save()
  emit('init',new_flat_holonomy=[.90,1.10,1.30,1.20],new_Hgap=st[2]['Hgap'],new_index=st[2]['index'])
  # Mixed exact random-scan pair swaps and exact heatbath across three masses.
  for epoch in range(a.passes+1):
    for j in range(a.swaps):
      i=int(rng.integers(2));k=i+1;F=E.pfmat(st);lr=F[i,k]+F[k,i]-F[i,i]-F[k,k];lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
      if ok:st[i],st[k]=st[k],st[i]
      emit('swap',epoch=epoch,pair=[i,k],accepted=ok,logratio=float(lr),logu=lu)
    if epoch==a.passes:break
    perms,ww=E.weights(st);p=perms[int(rng.choice(6,p=ww))];st=[st[i] for i in p];emit('perm',epoch=epoch,assignment=p,probs=ww.tolist())
    for slot,m in enumerate(E.MASSES):
      s=st[slot];u,v,p,ll,ac,tr,axisac,axistr=gauge_block(g,s['U'],s['V'],s['P'],s['logs'],rng,6.,a.steps,.025,.25,'distributed')
      with threadpool_limits(limits=2):A,gap,index=L.spectrum(g,u)
      assert gap>1/np.sqrt(2)-1e-10
      lr=L.logpf(A,m)-L.logpf(s['A'],m);lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
      if ok:
        s=dict(U=u,V=v,P=p,logs=ll,A=A,tag=s['tag']);register(s);st[slot]=s
      emit('local',epoch=epoch,slot=slot,accepted=ok,logratio=float(lr),logu=lu,Hgap=gap,index=index,axis_accept=axisac,axis_trial=axistr,local_accept=ac,local_trial=tr)
  # Evaluate actual finite bare massless K-S reader at final 3 configs (skip near kernels).
  for slot,s in enumerate(st):
    if s['A'].min()<1e-6:
      print(json.dumps(dict(event='reader_skip',slot=slot,cid=s['cid'],why='near kernel requires exterior')),flush=True);continue
    k,info,res,nv,nt,calls=k_s(g,s['U'])
    print(json.dumps(dict(event='reader',slot=slot,cid=s['cid'],tag=s['tag'],ks_real=k.real.tolist(),ks_imag=k.imag.tolist(),cg=info,d_residual=res,v_norm=nv,reader_norm=nt,sign_calls=calls,logweight0=L.logpf(s['A'],0)-L.logpf(s['A'],E.MASSES[slot]),elapsed=time.monotonic()-t)),flush=True)
if __name__=='__main__':main()
