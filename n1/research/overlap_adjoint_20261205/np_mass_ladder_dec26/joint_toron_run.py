"""Actual determinant corrected joint U,V toron block, no stationary inference."""
import inspect,json,time
import numpy as np
from threadpoolctl import threadpool_limits
import bridge as B
import ladder as L
import replica_exchange as E
import joint_toron_probe as J
# The unchanged gauge-only kernel, except toron branch now moves V by a conditional Haar rotation.
src=inspect.getsource(B.gauge_block)
s="p=geo.all_faces(u);new=np.array([logplaquette(x,y,beta) for x,y in zip(p,V)])"
r="p=geo.all_faces(u);v=joint_transport(P,p,V)\n   if v is None:continue\n   new=np.array([logplaquette(x,y,beta) for x,y in zip(p,v)])"
assert src.count(s)==1 and src.count("U,P,logs=u,p,new")==1
src=src.replace(s,r).replace("U,P,logs=u,p,new","U,V,P,logs=u,v,p,new")
ns=B.__dict__.copy();ns['joint_transport']=J.joint_transport;exec(src,ns)
gauge_block=ns['gauge_block']
def main():
  t=time.monotonic();seed=812946;rng=np.random.default_rng(seed);g=B.Geometry((4,)*4);m=.4
  s=E.load('ladder_91304.npz',-1,0,g);before=L.adj(g,s['U'])
  u,v,p,ll,ac,tr,axisac,axistr=gauge_block(g,s['U'],s['V'],s['P'],s['logs'],rng,6.,1600,.02,.25,'distributed')
  with threadpool_limits(limits=2):A,gap,index=L.spectrum(g,u)
  lr=L.logpf(A,m)-L.logpf(s['A'],m);lu=float(np.log(rng.uniform()));ok=bool(lu<lr)
  if ok:U,V,AA=u,v,A
  else:U,V,AA=s['U'],s['V'],s['A']
  np.savez_compressed('joint_toron_812946.npz',U=np.array([s['U'],U]),Vaux=np.array([s['V'],V]),Aev=np.array([s['A'],AA]),seed=np.array([seed]),shape=np.array([4]*4),mass=np.array([m]),beta=np.array([6.]))
  print(json.dumps(dict(seed=seed,mass=m,steps=1600,angle=.25,toron_prob=.02,axis_accept=axisac,axis_trial=axistr,local_accept=ac,local_trial=tr,outer_accepted=ok,logratio=float(lr),logu=lu,H_gap=gap,index=index,adjoint_before=before,adjoint_after=L.adj(g,U),min_A=float(AA.min()),logweight0=float(L.logpf(AA,0)-L.logpf(AA,m)),seconds=time.monotonic()-t)),flush=True)
if __name__=='__main__':main()
