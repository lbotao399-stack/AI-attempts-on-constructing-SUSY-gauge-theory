"""Paired charge/neutral raw source readers on actual accepted 4³×6 configurations.
Full Wick and fixed-gauge connected neutral pieces; literal massless centered P.
No stationary or physical-normalization claim."""
import numpy as np,itertools,json,time,argparse
from scipy.linalg import eigh,solve
from threadpoolctl import threadpool_limits
import bridge as B, ladder as L, anomaly_readers as A
ORIGINS=((0,0,0,0),(1,1,1,1));OFFSETS=((1,1,0,0),(1,0,1,1),(0,1,1,2),(2,1,0,1),(1,1,1,3))
NEUT=[(a,b) for a in (0,1) for b in (2,3)]
def neutral_mean(M):
 return np.array([np.trace(M[3*a:3*a+3,3*b:3*b+3]) for a,b in NEUT])
def neutral_cross(M):
 out=np.zeros((4,4),complex)
 for i,(a,b) in enumerate(NEUT):
  for j,(c,d) in enumerate(NEUT):
   out[i,j]=np.sum(-M[3*a:3*a+3,3*c:3*c+3]*M[3*b:3*b+3,3*d:3*d+3]+M[3*a:3*a+3,3*d:3*d+3]*M[3*b:3*b+3,3*c:3*c+3])
 return out
def charge(M,a,b,c,d):
 return np.sum(-M[3*a:3*a+3,3*c:3*c+3]*M[3*b:3*b+3,3*d:3*d+3]+M[3*a:3*a+3,3*d:3*d+3]*M[3*b:3*b+3,3*c:3*c+3])
def read(g,U):
 pairs=[(tuple((i+j)%n for i,j,n in zip(y,off,g.shape)),y,off) for y in ORIGINS for off in OFFSETS];sites=list(dict.fromkeys([y for _,y,_ in pairs]+[x for x,_,_ in pairs]));ix={x:i for i,x in enumerate(sites)}
 H=g.H(U).toarray(order='F');assert np.max(abs(H-H.conj().T))<1e-11
 with threadpool_limits(limits=2):
  e,Q=eigh(H,overwrite_a=True,check_finite=False,driver='evd');del H
  assert min(abs(e))>1/np.sqrt(2)-1e-10 and np.count_nonzero(e>0)==g.n//2
  V=Q[:,e>0];del Q;D=g.ch[:,None]*(V@V.conj().T);del V;D.flat[::g.n+1]+=(1-g.ch)/2
  R=np.zeros((g.n,12*len(sites)),complex);ci=np.kron(A.CI,np.eye(3))
  for i,y in enumerate(sites):R[12*g.idx[y]:12*g.idx[y]+12,12*i:12*i+12]=ci
  X=solve(D,R,assume_a='gen',check_finite=False);res=float(np.linalg.norm(D@X-R)/np.linalg.norm(R));P=-X+R
 ch=np.tile(np.repeat([1.,1.,-1.,-1.],3),len(sites));err=float(np.max(abs((g.ch[:,None]+ch[None,:])*P)))
 def block(x,y):return P[12*g.idx[x]:12*g.idx[x]+12,12*ix[y]:12*ix[y]+12]
 skew=max(float(np.max(abs(block(x,y)+block(y,x).T))) for x,y in itertools.product(sites,repeat=2));out=[]
 for x,y,off in pairs:
  M=block(x,y);mx=neutral_mean(block(x,x));my=neutral_mean(block(y,y));cc=neutral_cross(M);disc=mx[:,None]*my[None,:]
  b21=charge(M,2,3,0,1);b12=charge(M,0,1,2,3);samep=charge(M,0,1,0,1);samem=charge(M,2,3,2,3)
  jx,_,kx,_=A.reader_rows(g,U,x);_,ly,_,sy=A.reader_rows(g,U,y)
  out.append(dict(x=x,y=y,offset=off,B21=A.fmt(b21),B12=A.fmt(b12),B11=A.fmt(samep),B22=A.fmt(samem),neutral_mean_x=A.fmt(mx),neutral_mean_y=A.fmt(my),neutral_fixed_connected=A.fmt(cc),neutral_disconnected=A.fmt(disc),neutral_full=A.fmt(cc+disc),JLambda=A.fmt((jx@M@ly.T).ravel()),oldKS=A.fmt((kx@M@sy.T).ravel())))
 return dict(D_residual=res,same_chiral_centered_error=err,block_skew_error=skew,Hgap=float(min(abs(e))),profiles=out)
def main():
 p=argparse.ArgumentParser();p.add_argument('--ids',default='3,4');p.add_argument('--archive',default='larger_replica_944865.npz');a=p.parse_args();t=time.monotonic()
 with np.load(a.archive,allow_pickle=False) as z:
  ids=list(map(int,a.ids.split(',')));g=B.Geometry(tuple(map(int,z['shape'])));ix=[list(z['config_ids']).index(i) for i in ids] if 'config_ids' in z.files else ids;U=z['U'][ix];ev=z['Aev'][ix];tags=z['config_tags'][ix];mass=z['masses']
 for cid,u,v,tag in zip(ids,U,ev,tags):
  assert v.min()>1e-6
  out=read(g,u);print(json.dumps(dict(cid=cid,tag=int(tag),shape=list(map(int,g.shape)),min_A=float(v.min()),log_Pf0_Pfm=[L.logpf(v,0)-L.logpf(v,m) for m in mass],elapsed=time.monotonic()-t,**out)),flush=True)
if __name__=='__main__':main()
