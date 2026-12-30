import sys,math,time,json
import numpy as np
from scipy.sparse.linalg import cg, LinearOperator
import bridge as B
JS=np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]])
CHI=np.diag([1,1,-1,-1]); CS=JS@CHI
import itertools
planes=list(itertools.combinations(range(4),2))
def rows(g,U,x,beta):
  def path(x,seq):
    q=B.I2.copy()
    for mu,di in seq:
      y=list(x);y[mu]=(y[mu]+di)%g.shape[mu];y=tuple(y)
      q=q@(U[g.lk[x,mu]] if di==1 else B.dag(U[g.lk[y,mu]]));x=y
    return q
  R=np.zeros((24,g.n),complex)
  for ip,(mu,nu) in enumerate(planes):
    seqs=[[(mu,1),(nu,1),(mu,-1),(nu,-1)],[(nu,1),(mu,-1),(nu,-1),(mu,1)],[(mu,-1),(nu,-1),(mu,1),(nu,1)],[(nu,-1),(mu,1),(nu,1),(mu,-1)]]
    c=sum((q-B.dag(q) for q in (path(x,s) for s in seqs)),np.zeros((2,2),complex))/8
    a=np.array([1j*np.trace(s@c) for s in B.S]).real/(2/np.sqrt(beta))
    for spin in range(4):
      start=12*g.idx[x]+3*spin;R[4*ip+spin,start:start+3]=a
  return R
def k_s(g,U):
  R=rows(g,U,(0,0,0,0),6);T=rows(g,U,(0,0,0,g.shape[3]//2),6)
  coeff=np.array([(CS@(B.G[mu]@B.G[nu]-B.G[nu]@B.G[mu])/2)[0,0] for mu,nu in planes])
  kr=np.zeros(24,complex);kr[::4]=coeff;r=kr@R
  Sm=np.zeros((8,24),complex)
  for mu in range(4):
    for ip,(rho,sigma) in enumerate(planes):
      gm=(B.G[rho]@B.G[sigma]-B.G[sigma]@B.G[rho])/2
      Sm[2*mu:2*mu+2,4*ip:4*ip+4]=(gm@B.G[mu])[:2,:]
  # Sign approximation same H window/degree as earlier pilot; use m=.8 only to initialize class.
  model=B.FractionalAction(g,g.H(U),.8)
  v=np.einsum('st,ytc->ysc',CS,r.reshape(-1,4,3)).ravel()
  rhs=(v+model.sign(g.ch*v))/2
  A=lambda z:(2*z+g.ch*model.sign(z)+model.sign(g.ch*z))/4
  x,info=cg(LinearOperator((g.n,g.n),matvec=A,dtype=np.dtype(complex)),rhs,rtol=1e-11,atol=0,maxiter=300)
  res=np.linalg.norm((x+g.ch*model.sign(x))/2-v)
  p=-x+v
  out=-(Sm@T)@p
  return out,info,float(res),float(np.linalg.norm(v)),float(np.linalg.norm(Sm@T)),model.calls
if __name__=='__main__':
 for path in sys.argv[1:]:
  z=np.load(path,allow_pickle=False);g=B.Geometry(tuple(z['shape']))
  for i,(U,A) in enumerate(zip(z['U'],z['Aev'])):
    if A.min()<1e-6:print('skip small singular, require exterior split',flush=True);continue
    k,info,res,nv,nt,calls=k_s(g,U)
    print(json.dumps(dict(seed=int(z['seed']),block=i,ks_real=k.real.tolist(),ks_imag=k.imag.tolist(),cg=info,d_residual=res,v_norm=nv,reader_norm=nt,min_A=float(A.min()),sign_calls=calls)),flush=True)
