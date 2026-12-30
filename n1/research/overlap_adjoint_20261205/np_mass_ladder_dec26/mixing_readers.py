"""Held-out raw H4 S/T current profile evaluation, exact symmetric rank-one channel."""
import numpy as np,json,time
import anomaly_readers as A
import bridge as B
import ladder as L
from readers import rows
Traw=np.zeros((4,6,4,4),complex)
for p,(mu,nu) in enumerate(A.PLANES):Traw[mu,p]=B.G[nu];Traw[nu,p]=-B.G[mu]
TP=np.array([sum(A.T[mu,1,d]*Traw[mu,:,1,:] for mu in range(4)) for d in (2,3)])
assert np.array_equal(TP,-A.J/2)
TRAIN_OFFSETS=A.OFFSETS
A.OFFSETS=TRAIN_OFFSETS+((1,0,0,2),(0,2,1,1),(2,0,1,0),(1,2,1,1))
def main():
 t=time.monotonic();g=B.Geometry((4,)*4);z=np.load('joint_four_944831.npz',allow_pickle=False)
 for cid in (0,1,2,3):
  U=z['U'][cid];ev=z['Aev'][cid];assert ev.min()>1e-6
  P,res,err,gap,index=A.centered_blocks(g,U);out=A.evaluate(g,U,P);profiles=[]
  for o in out:
   y=o['y'];x=o['x'];iy=A.ORIGINS.index(y);rr=rows(g,U,x,6)[:,12*g.idx[x]:12*g.idx[x]+12]
   T=TP.reshape(2,24)@rr;_,Ly,*_=A.reader_rows(g,U,y)
   nT=(T@A.block(g,P,x,iy)@Ly.T).ravel();nS=o['JLambda']
   profiles.append({**{k:o[k] for k in ('y','x','offset')},'is_new_offset':o['offset'] not in TRAIN_OFFSETS,**{k:A.fmt(o[k]) for k in ('JLambda','derivative','oldKS')},'TLambda':A.fmt(nT),'rank_relation_error':float(np.max(abs(nT+nS/2)))})
  print(json.dumps(dict(cid=cid,tag=int(z['config_tags'][cid]),mass=float(z['masses'][cid]),min_A=float(ev.min()),logweights=[L.logpf(ev,0)-L.logpf(ev,m) for m in z['masses']],D_residual=res,same_chiral_centered_error=err,Hgap=gap,index=index,elapsed=time.monotonic()-t,profiles=profiles)),flush=True)
if __name__=='__main__':main()
