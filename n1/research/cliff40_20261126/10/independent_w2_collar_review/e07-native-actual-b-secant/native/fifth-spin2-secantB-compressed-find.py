"""Proposal only. A later exact directed root/deck certificate is mandatory."""
from pathlib import Path
from fractions import Fraction as F
import json
import numpy as np
from scipy.optimize import least_squares
p=Path('fifth-spin2-secantB-fullpressure.json');j=json.loads(p.read_text())
mom=lambda z:float(sum(map(F,z['interval']))/2)
key=[(a,n-a)for n in (0,2,4,6)for a in range(n+1)]
W=np.array([mom(j['weights'][f'{a},{b}'])for a,b in key]);W/=W[0]
p=Path('fifth-spin2-secantB-receiver.json');d=json.loads(p.read_text())
orig=np.array([[float(F(x))for x in row]for row in d['disk_nodes']])
V=np.array([orig[:,0]**a*orig[:,1]**b for a,b in key])
U,S,_=np.linalg.svd(V);normal=U.T/S[:,None]
np.seterr(all="ignore")

rng=np.random.default_rng(1128972)
def cols(x,y):return np.array([x**a*y**b for a,b in key])
def fit(N,k):
 x0=np.r_[np.linspace(.81,.991,N)+.01*rng.normal(size=N),0.4*rng.normal(size=N),np.ones(N)/N]
 x0[:N]=np.clip(x0[:N],.65,.996);x0[N:2*N]=np.clip(x0[N:2*N],-.8,.8)
 def fn(p):
  x,v,w=p.reshape((3,N));y=v*np.sqrt(1-x*x)
  return normal@(cols(x,y)@w-W)
 def jac(p):
  x,v,w=p.reshape((3,N));r=np.sqrt(1-x*x);y=v*r
  A=np.array([a*x**(a-1)*y**b if a else np.zeros(N)for a,b in key])
  B=np.array([b*x**a*y**(b-1) if b else np.zeros(N)for a,b in key])
  return normal@np.hstack([(A-B*v*x/r)*w,B*r*w,cols(x,y)])
 lo=np.r_[np.ones(N)*.50,-np.ones(N)*.999,np.ones(N)*.00002]
 hi=np.r_[np.ones(N)*.99999,np.ones(N)*.999,np.ones(N)]
 sol=least_squares(fn,x0,bounds=(lo,hi),jac=jac,max_nfev=400,ftol=1e-13,xtol=1e-13,gtol=1e-13)
 err=np.linalg.norm(fn(sol.x),ord=np.inf)
 x,v,w=sol.x.reshape((3,N));y=v*np.sqrt(1-x*x)
 return err, x,y,w
for N in (8,9,10):
 for k in range(4):
  e,x,y,w=fit(N,k)
  if e<1e-8 and min(1-x*x-y*y)>2e-5 and min(w)>5e-5:
   print(json.dumps(dict(status='PROPOSAL_NUMERICAL_ONLY_NOT_A_CERTIFICATE',N=N,whitened_residual=e,nodes=np.stack([x,y,w],1).tolist())));raise SystemExit
raise RuntimeError('no compressed proposal')
