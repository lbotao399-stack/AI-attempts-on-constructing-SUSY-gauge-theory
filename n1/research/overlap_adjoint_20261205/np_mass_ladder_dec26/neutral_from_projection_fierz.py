"""Paired raw source reader from already computed overlap sign projector.
No redundant spectral solve; same ordered finite bare sources."""
import numpy as np,itertools
import protected_fierz as F
import bridge as B,anomaly_readers as A,charge_neutral_readers as C
from larger_bridge import literal_center_from_projection
def actual_readers(g,U,Proj):
 pairs=[(tuple((i+j)%n for i,j,n in zip(y,off,g.shape)),y,off) for y in C.ORIGINS for off in C.OFFSETS]
 sites=list(dict.fromkeys([y for _,y,_ in pairs]+[x for x,_,_ in pairs]));ix={x:i for i,x in enumerate(sites)}
 P,res,err=literal_center_from_projection(g,Proj,sites)
 def block(x,y):return P[12*g.idx[x]:12*g.idx[x]+12,12*ix[y]:12*ix[y]+12]
 skew=max(float(np.max(abs(block(x,y)+block(y,x).T))) for x,y in itertools.product(sites,repeat=2));out=[]
 for x,y,off in pairs:
  M=block(x,y);mx=C.neutral_mean(block(x,x));my=C.neutral_mean(block(y,y));cc=C.neutral_cross(M);disc=mx[:,None]*my[None,:]
  b21=C.charge(M,2,3,0,1);b12=C.charge(M,0,1,2,3);samep=C.charge(M,0,1,0,1);samem=C.charge(M,2,3,2,3)
  jx,_,kx,_=A.reader_rows(g,U,x);_,ly,_,sy=A.reader_rows(g,U,y)
  der=[]
  for mu in range(4):
   xp=list(x);xm=list(x);xp[mu]=(xp[mu]+1)%g.shape[mu];xm[mu]=(xm[mu]-1)%g.shape[mu];xp=tuple(xp);xm=tuple(xm);assert x!=y and xp!=y and xm!=y
   der.append((A.B21(block(xp,y))-A.B21(block(xm,y)))/2)
  d=np.array([sum(A.T[mu,1,b]*der[mu] for mu in range(4)) for b in (2,3)])
  out.append(dict(x=x,y=y,offset=off,B21=A.fmt(b21),B12=A.fmt(b12),B11=A.fmt(samep),B22=A.fmt(samem),neutral_mean_x=A.fmt(mx),neutral_mean_y=A.fmt(my),neutral_fixed_connected=A.fmt(cc),neutral_disconnected=A.fmt(disc),neutral_full=A.fmt(cc+disc),JLambda=A.fmt((jx@M@ly.T).ravel()),oldKS=A.fmt((kx@M@sy.T).ravel()),derivative=A.fmt(d),protected=F.cf(M,mx,my)))
 return dict(D_residual=res,same_chiral_centered_error=err,block_skew_error=skew,profiles=out)
