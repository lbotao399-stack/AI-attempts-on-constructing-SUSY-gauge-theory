from fractions import Fraction as F
from pathlib import Path
import numpy as np
from certify_inertia import orient,build_lib
from wilson_gauge import geometry, initial
from ward_sample import shifts,form
from certify_stencil import matrix
here=Path(__file__).resolve().parent;lib=build_lib(here/'product_bound.so');n=2;geo=geometry(n)
u=initial(n,np.random.default_rng(1721),True);p=np.rint(u*(1<<27)).astype('<i4');uq=p.astype(float);uq/=np.linalg.norm(uq,axis=-1,keepdims=True);m=F(-7,8);ref=form(geo,*shifts(uq,geo),float(m))[0];h=matrix(p,n,m,25);err=np.linalg.norm(ref-h,2);assert err<84/2**25
out=orient(p,n,m,25,F(1,1024),lib);assert out['negative']==sum(np.linalg.eigvalsh(ref)<0);print('random',err,out)
coords,_,_=geo;u=initial(n,np.random.default_rng(0),False)
for mu in range(4):
 pp=coords[:,mu-1] if mu%2 else np.where(coords[:,mu]==n-1,-n*coords[:,mu+1],0);ang=np.pi*pp/n**2;u[:,mu,0]=np.cos(ang);u[:,mu,3]=np.sin(ang)
p=np.rint(u*(1<<27)).astype('<i4');out=orient(p,n,F(-5,4),25,F(1,1024),lib);print('flux',out);assert out['sign']==-1
