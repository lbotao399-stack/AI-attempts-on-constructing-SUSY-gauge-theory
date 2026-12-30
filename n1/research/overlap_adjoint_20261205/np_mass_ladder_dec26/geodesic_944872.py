"""Deterministic gauge-aligned interpolation of one retained .1 finite path; no sampling inference."""
import bridge as B, ladder as L, numpy as np, json,time,sys,itertools,hashlib
from larger_bridge import dense_spectrum_projector
from neutral_from_projection_fierz import actual_readers
from threadpoolctl import threadpool_limits
from pathlib import Path
def logcoef(x,y):
 R=x.conj().transpose(0,2,1)@y
 c=np.trace(R,axis1=1,axis2=2).real/2
 q=np.einsum('aij,nji->na',B.S,R).imag/2
 norm=np.linalg.norm(q,axis=1);th=np.arctan2(norm,c)
 assert np.min(c)>0
 unit=np.divide(q,norm[:,None],out=np.zeros_like(q),where=norm[:,None]>1e-15)
 return th,np.einsum('na,aij->nij',unit,B.S)
def setup(x,y):
 th,A=logcoef(x,y)
 def f(s):
  return x@(np.cos(s*th)[:,None,None]*B.I2+1j*np.sin(s*th)[:,None,None]*A)
 assert np.max(abs(f(0)-x))<1e-12 and np.max(abs(f(1)-y))<1e-12
 return f,th
def dist(x):return np.sqrt(np.sum(abs(x-B.I2)**2,axis=(1,2))/2)
def main():
 t=time.monotonic();path='larger_944872.npz';z=np.load(path,allow_pickle=False);g=B.Geometry(tuple(map(int,z['shape'])))
 f,tu=setup(*z['U']);v,tv=setup(*z['Vaux']);a=np.array(g.links);lf=tu[a].sum(axis=1);lim=1/240
 def support(s):
  u=f(s);w=v(s);a,b,c,d=np.moveaxis(u[np.array(g.links)],1,0)
  p=a@b@c.conj().transpose(0,2,1)@d.conj().transpose(0,2,1)
  vals=np.array([dist(w),dist(p.conj().transpose(0,2,1)@w),dist(p)])
  assert np.max(vals[:2])<lim
  return vals
 grid=np.linspace(0,1,257);all_support=np.array([support(s).max(axis=1) for s in grid])
 lips=np.array([tv.max(),(lf+tv).max(),lf.max()]);bound=all_support.max(axis=0)+lips/512
 assert max(bound[:2])<lim
 print(json.dumps(dict(event='support',input_sha256=hashlib.sha256(Path(path).read_bytes()).hexdigest(),grid_points=257,collar=lim,max_theta=[float(tu.max()),float(tv.max())],max_grid=all_support.max(axis=0).tolist(),lipschitz=lips.tolist(),all_path_bound=bound.tolist(),margin=float(lim-max(bound[:2])),elapsed=time.monotonic()-t)),flush=True)
 np.savez_compressed('geodesic_944872_support.npz',grid=grid,all_support=all_support,lips=lips,bound=bound,thetaU=tu,thetaV=tv)
 for s in [float(i) for i in sys.argv[1:]] or [.25,.5,.75]:
  u=f(s);w=v(s);sup=support(s)
  with threadpool_limits(limits=2):
   ae,proj,gap,index=dense_spectrum_projector(g,u)
   data=actual_readers(g,u,proj)
  assert index==0 and min(ae)>1e-8
  np.savez_compressed(f'geodesic_944872_{s:.2f}.npz',U=u,Vaux=w,Aev=ae,Hgap=gap,index=index,s=s,support=sup)
  print(json.dumps(dict(event='point',s=s,elapsed=time.monotonic()-t,Hgap=gap,index=index,min_A=float(min(ae)),max_support=sup.max(axis=1).tolist(),adjoint=L.adj(g,u),data=data)),flush=True)
  del proj
if __name__=='__main__':main()
