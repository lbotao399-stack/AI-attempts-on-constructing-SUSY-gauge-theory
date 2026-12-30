"""Bare Eq33 J_{- dotβ -}–Λ_+ and ∂barφ–φ readers, finite AP 4^4.
Not fitted fields, Ward coefficient, stationary/continuum measurement.
"""
import numpy as np,itertools,json,time,argparse
from scipy.linalg import eigh,solve
from scipy.sparse import block_diag
from threadpoolctl import threadpool_limits
import bridge as B
import ladder as L
from readers import rows
CI=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]],complex)
PLANES=list(itertools.combinations(range(4),2))
GF=np.array([B.G[a]@B.G[b] for a,b in PLANES])
T=B.G@CI
LAM=np.zeros((6,4),complex);LAM[:,1]=2*(GF@CI)[:,0,0];LAM[:,0]=-2*(GF@CI)[:,0,1]
J=np.array([sum(T[mu,1,d]*(GF@B.G[mu])[:,1,:] for mu in range(4)) for d in (2,3)])
SM=np.array([(GF@B.G[mu])[:,sp,:] for mu in range(4) for sp in (0,1)])
K=np.zeros((6,4),complex);K[:,0]=(CI@GF)[:,0,0] # old K-S raw candidate, not Λ
ORIGINS=((0,0,0,0),(1,1,1,1))
OFFSETS=((1,1,0,0),(1,0,1,1),(0,1,1,2),(2,1,0,1))
def reader_rows(g,U,x):
 # rows(FX) from old literal clover helper: first dimension plane*spin, columns site slots.
 R=rows(g,U,x,6.)
 rr=R[:,12*g.idx[x]:12*g.idx[x]+12]
 return J.reshape(2,24)@rr,LAM.reshape(1,24)@rr,K.reshape(1,24)@rr,SM.reshape(8,24)@rr
def centered_blocks(g,U):
 H=g.H(U).toarray(order='F')
 assert np.max(abs(H-H.conj().T))<1e-10
 with threadpool_limits(limits=2):
  e,V=eigh(H,overwrite_a=True,check_finite=False,driver='evd')
  assert min(abs(e))>1/np.sqrt(2)-1e-10
  V=V[:,e>0];Proj=V@V.conj().T
  # D=(I−Γ)/2+Γ P_+(H)
  D=g.ch[:,None]*Proj
  D.flat[::g.n+1]+=(1-g.ch)/2
  nrows=12*len(ORIGINS);R=np.zeros((g.n,nrows),complex)
  ci=np.kron(CI,np.eye(3))
  for i,y in enumerate(ORIGINS):R[12*g.idx[y]:12*g.idx[y]+12,12*i:12*i+12]=ci
  X=solve(D,R,assume_a='gen',check_finite=False)
  residual=float(np.linalg.norm(D@X-R)/np.linalg.norm(R))
  P=-X+R
 # Literal center anticommutator: opposite chirality only, includes all contact subtraction.
 err=float(np.max(abs((g.ch[:,None]+np.tile(np.repeat([1.,1.,-1.,-1.],3),len(ORIGINS))[None,:])*P)))
 return P,residual,err,float(min(abs(e))),int(g.n//2-len(e[e>0]))
def block(g,P,x,iy):return P[12*g.idx[x]:12*g.idx[x]+12,12*iy:12*iy+12]
def B21(M):
 # raw Wick field order (x2a,x3a,y0b,y1b); same chirality local entries vanish.
 return np.sum(-M[6:9,0:3]*M[9:12,3:6]+M[6:9,3:6]*M[9:12,0:3])
def evaluate(g,U,P):
 out=[]
 for iy,y in enumerate(ORIGINS):
  jy,ly,ky,sy=reader_rows(g,U,y)
  for off in OFFSETS:
   x=tuple((a+b)%4 for a,b in zip(y,off));jx,lx,kx,sx=reader_rows(g,U,x);M=block(g,P,x,iy)
   N=(jx@M@ly.T).ravel()
   old=(kx@M@sy.T).ravel()
   deriv=[]
   for mu in range(4):
    xp=list(x);xm=list(x);xp[mu]=(xp[mu]+1)%4;xm[mu]=(xm[mu]-1)%4;xp=tuple(xp);xm=tuple(xm)
    assert x!=y and xp!=y and xm!=y
    deriv.append((B21(block(g,P,xp,iy))-B21(block(g,P,xm,iy)))/2)
   V=np.array([sum(T[mu,1,d]*deriv[mu] for mu in range(4)) for d in (2,3)])
   out.append(dict(y=y,x=x,offset=off,JLambda=N,B21=B21(M),derivative=V,oldKS=old))
 return out
def gauge_check(g,U,P,out):
 # Exact H covariance with adjoint rotations; calculate transformed P columns by identity.
 rng=np.random.default_rng(944835);q=np.array([B.haar(rng) for _ in g.sites]);qd=q.conj().transpose(0,2,1)
 X=np.array([q[g.idx[x]]@U[i]@qd[g.idx[g.nb(x,mu)]] for i,(x,mu) in enumerate(g.lkeys)])
 rr=np.array([(np.einsum('aij,bji->ab',B.S,w@B.S@B.dag(w))/2).real for w in q]);bb=np.array([np.kron(np.eye(4),r) for r in rr]);G=block_diag(bb,format='csr')
 Hdiff=g.H(X)-G@g.H(U)@G.T;herror=float(np.max(abs(Hdiff.data))) if Hdiff.nnz else 0.
 PP=G@P
 for iy,y in enumerate(ORIGINS):PP[:,12*iy:12*iy+12]=PP[:,12*iy:12*iy+12]@bb[g.idx[y]].T
 new=evaluate(g,X,PP)
 errors={key:max(float(np.max(abs(a[key]-b[key]))) for a,b in zip(out,new)) for key in ('JLambda','B21','derivative','oldKS')}
 return dict(H_covariance=herror,reader_covariance=errors,method='literal H conjugation plus exact propagator covariance, no second diagonalization')
def fmt(x):
 z=np.asarray(x);return dict(real=z.real.tolist(),imag=z.imag.tolist())
def main():
 p=argparse.ArgumentParser();p.add_argument('--ids',default='10,9,11,8');p.add_argument('--archive',default='joint_four_944831.npz');p.add_argument('--gauge-check',action='store_true');a=p.parse_args()
 t=time.monotonic();g=B.Geometry((4,)*4);z=np.load(a.archive,allow_pickle=False);mass_by_id={int(i):float(m) for i,m in zip(z['event_config_ids'][-1],z['masses'])}
 for cid in map(int,a.ids.split(',')):
  U=z['U'][cid];A=z['Aev'][cid];assert A.min()>1e-6
  P,res,err,gap,index=centered_blocks(g,U);out=evaluate(g,U,P)
  result=dict(id=cid,tag=int(z['config_tags'][cid]),mass=mass_by_id.get(cid),min_A=float(A.min()),Hgap=gap,index=index,D_residual=res,same_chiral_centered_error=err,elapsed=time.monotonic()-t,logweights=[L.logpf(A,0)-L.logpf(A,m) for m in z['masses']],profiles=[{**{k:o[k] for k in ('y','x','offset')},**{k:fmt(o[k]) for k in ('JLambda','B21','derivative','oldKS')}} for o in out])
  if a.gauge_check:result['gauge_check']=gauge_check(g,U,P,out)
  print(json.dumps(result),flush=True)
if __name__=='__main__':main()
