"""Independent symmetric negative s=-.25 dense readout with collar proof."""
import bridge as B,ladder as L,numpy as np,json,time
from geodesic_944872 import setup,dist
from larger_bridge import dense_spectrum_projector
from neutral_from_projection_fierz import actual_readers
from threadpoolctl import threadpool_limits
def main():
 t=time.monotonic();z=np.load('larger_944872.npz',allow_pickle=False);g=B.Geometry(tuple(map(int,z['shape'])));f,tu=setup(*z['U']);v,tv=setup(*z['Vaux']);ix=np.array(g.links);lf=tu[ix].sum(axis=1);lips=np.array([tv.max(),(lf+tv).max(),lf.max()]);lim=1/240
 def supp(s):
  u=f(s);w=v(s);a,b,c,d=np.moveaxis(u[ix],1,0);p=a@b@c.conj().transpose(0,2,1)@d.conj().transpose(0,2,1)
  return np.array([dist(w),dist(p.conj().transpose(0,2,1)@w),dist(p)])
 grid=np.linspace(-.25,0,257);values=np.array([supp(s).max(axis=1) for s in grid]);bounds=values.max(axis=0)+lips*.25/512
 assert max(bounds[:2])<lim
 hgap=1.0131507639244342-.25*4*tu.reshape(-1,4).max(axis=0).sum();Dgap=np.sqrt(z['Aev'][0].min())-(1.0131507639244342-hgap)/(1.0131507639244342+hgap)
 assert min(hgap,Dgap)>0
 print(json.dumps(dict(event='support',grid=257,max_support=values.max(axis=0).tolist(),bounds=bounds.tolist(),margin=float(lim-max(bounds[:2])),Hgap_bound=float(hgap),Dgap_bound=float(Dgap))),flush=True)
 np.savez_compressed('negative_geodesic_944872_support.npz',grid=grid,values=values,bounds=bounds,lips=lips)
 s=-.25;u=f(s);w=v(s);sup=supp(s)
 with threadpool_limits(limits=2):
  ae,proj,gap,index=dense_spectrum_projector(g,u);data=actual_readers(g,u,proj)
 assert index==0 and min(ae)>0
 np.savez_compressed('negative_geodesic_944872.npz',U=u,Vaux=w,Aev=ae,Hgap=gap,index=index,s=s,support=sup)
 print(json.dumps(dict(event='point',s=s,elapsed=time.monotonic()-t,Hgap=gap,index=index,min_A=float(min(ae)),data=data)),flush=True)
if __name__=='__main__':main()
