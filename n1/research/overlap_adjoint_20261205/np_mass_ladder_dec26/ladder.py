import os,sys,time,json
import numpy as np
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits
import bridge as B
import argparse
masses=np.array([.8,.6,.4,.2,.0])
def spectrum(g,U):
    H=g.H(U).toarray(order='F')
    e,V=eigh(H,overwrite_a=True,check_finite=False,driver='evd')
    P=V[:,e>0]; pos=(g.ch>0); M=P[pos,:]; N=P[~pos,:]
    # S=2P-I, A=(I+{Gamma,S}/2)/2. A_+=MM*, A_-=I-NN*.
    vp=eigh(M@M.conj().T,eigvals_only=True,overwrite_a=True,check_finite=False)
    vn=1-eigh(N@N.conj().T,eigvals_only=True,overwrite_a=True,check_finite=False)
    vals=np.r_[vp,vn]
    assert vals.min()>-1e-10 and vals.max()<1+1e-10
    vals=np.clip(vals,0,1)
    return vals,float(min(abs(e))),int(len(e)//2-P.shape[1])
def logpf(v,m):
    a=m*m+(1-m*m)*v
    if np.any(a<=0):return -np.inf
    return float(np.log(a).sum()/4)
def adj(g,U):
    out=[]
    for mu in range(4):
      q=[]
      for x in g.sites:
        if x[mu]!=0:continue
        y=list(x);h=B.I2.copy()
        for k in range(g.shape[mu]):
          y[mu]=k;h=h@U[g.lk[tuple(y),mu]]
        q.append((4*(h.trace().real/2)**2-1)/3)
      out.append(float(np.mean(q)))
    return out
def main():
  ap=argparse.ArgumentParser();ap.add_argument('--seed',type=int,required=True);ap.add_argument('--blocks',type=int,default=4);ap.add_argument('--steps',type=int,default=1000);ap.add_argument('--threads',type=int,default=2);ap.add_argument('--mass',type=float,default=.4);ap.add_argument('--toron-step',type=float,default=.5);ap.add_argument('--input',required=True);a=ap.parse_args()
  rng=np.random.default_rng(a.seed);g=B.Geometry((4,4,4,4));t=time.monotonic()
  z=np.load(a.input,allow_pickle=False);U=z['U'][-1];V=z['Vaux'][-1];P=g.all_faces(U);logs=np.array([B.logplaquette(p,v,6) for p,v in zip(P,V)])
  snapshots=[];records=[]
  with threadpool_limits(limits=a.threads):
    for b in range(a.blocks+1):
      acc=None;aa=None;trial=None
      if b==0:v,gap,idx=spectrum(g,U)
      else:
        UU,VV,PP,ll,local_accept,local_trials,axis_accept,axis_trials=B.gauge_block(g,U,V,P,logs,rng,6,a.steps,.01,a.toron_step,'distributed')
        vv,gg,ii=spectrum(g,UU)
        logratio=logpf(vv,a.mass)-logpf(v,a.mass)
        acc=bool(np.log(rng.uniform())<logratio)
        aa=axis_accept;trial=axis_trials
        if acc:U,V,P,logs,v,gap,idx=UU,VV,PP,ll,vv,gg,ii
      lp=[logpf(v,m) for m in masses]
      r=dict(seed=a.seed,block=b,bridge=a.mass,accepted=acc,axis_accept=aa,axis_trial=trial,adjoint=adj(g,U),min_A=float(v.min()),H_gap=gap,index=idx,log_pf=lp,log_weight0=logpf(v,0)-logpf(v,a.mass),plaquette_mean=float(np.mean([p.trace().real/2 for p in P])),elapsed_s=time.monotonic()-t)
      print(json.dumps(r),flush=True)
      snapshots.append((U.copy(),V.copy(),v.copy()))
      np.savez_compressed('ladder_'+str(a.seed)+'.npz',U=np.array([p[0] for p in snapshots]),Vaux=np.array([p[1] for p in snapshots]),Aev=np.array([p[2] for p in snapshots]),seed=a.seed,mass=a.mass,beta=6.,shape=g.shape,masses=masses)
if __name__=='__main__': main()
