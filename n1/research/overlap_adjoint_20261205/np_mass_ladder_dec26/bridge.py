#!/usr/bin/env python3
"""Positive-mass 4^4 overlap pseudofermion gauge-block MH prototype.
Target is the declared finite-polynomial Gaussian approximation, not exact floating
or massless. Lazy decision bounds eliminate polynomial truncation of accept/reject
in exact arithmetic, but rounding not interval-certified. No mixing inference.
"""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse,itertools,math,time,json
import numpy as np
from scipy.sparse import coo_matrix,diags
from numpy.polynomial.chebyshev import chebinterpolate
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
S=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]);I2=np.eye(2,dtype=complex);I4=np.eye(4)

def dag(a):return a.conj().T
def rand_r(rng,step):
 a=rng.normal(size=3);a/=np.linalg.norm(a);t=rng.uniform(-step,step);return np.cos(t)*I2+1j*np.sin(t)*np.einsum('a,aij->ij',a,S)
def haar(rng):
 q=rng.normal(size=4);q/=np.linalg.norm(q);return q[0]*I2+1j*np.einsum('a,aij->ij',q[1:],S)
def renorm(u):
 q=np.array([np.trace(u).real/2]+[(np.trace(a@u)/(2j)).real for a in S]);q/=np.linalg.norm(q);return q[0]*I2+1j*np.einsum('a,aij->ij',q[1:],S)
def logf(u):
 t=1-240**2*np.sum(abs(I2-u)**2)/2;return -1/t if t>0 else -np.inf
def logplaquette(p,v,beta):return logf(v)+logf(dag(p)@v)+beta*(np.trace(p).real/2-1)
class Geometry:
 def __init__(self,shape):
  self.shape=shape;assert len(shape)==4 and all(n>=2 and n%2==0 for n in shape)
  self.sites=list(itertools.product(*(range(n) for n in shape)));self.idx={x:i for i,x in enumerate(self.sites)};self.n=12*len(self.sites)
  self.ch=np.tile(np.repeat([1.,1.,-1.,-1.],3),len(self.sites));self.lkeys=[(x,mu) for x in self.sites for mu in range(4)];self.lk={k:i for i,k in enumerate(self.lkeys)}
  self.pkeys=[(x,mu,nu) for x in self.sites for mu,nu in itertools.combinations(range(4),2)];self.links=[];self.incident=[[] for _ in self.lkeys]
  for k,(x,mu,nu) in enumerate(self.pkeys):
   es=[self.lk[x,mu],self.lk[self.nb(x,mu),nu],self.lk[self.nb(x,nu),mu],self.lk[x,nu]];self.links.append(es)
   for e in set(es):self.incident[e].append(k)
 def nb(self,x,mu):y=list(x);y[mu]=(y[mu]+1)%self.shape[mu];return tuple(y)
 def face(self,U,i):
  a,b,c,d=self.links[i];return U[a]@U[b]@dag(U[c])@dag(U[d])
 def all_faces(self,U):return np.array([self.face(U,i) for i in range(len(self.links))])
 def H(self,U):
  ii=[];jj=[];vv=[]
  def block(i,j,A):
   a,b=np.nonzero(A);ii.extend(12*i+a);jj.extend(12*j+b);vv.extend(A[a,b])
  for i in range(len(self.sites)):block(i,i,3*np.eye(12))
  for l,(x,mu) in enumerate(self.lkeys):
   i=self.idx[x];j=self.idx[self.nb(x,mu)];sign=-1 if x[mu]==self.shape[mu]-1 else 1;u=U[l]
   r=(np.einsum('aij,bji->ab',S,u@S@dag(u))/2).real
   block(i,j,sign*np.kron((G[mu]-I4)/2,r));block(j,i,sign*np.kron((-G[mu]-I4)/2,r.T))
  H=diags(self.ch,dtype=float)@coo_matrix((vv,(ii,jj)),shape=(self.n,self.n)).tocsr();H.eliminate_zeros();return H

def root_axis(geo,U,mu):
 # Use holonomies of unchanged transverse links only. Choose largest invariant norm.
 # If axis is unresolved (near a central holonomy), caller uses isotropic R.
 axes=[]
 for nu in range(4):
  if nu==mu:continue
  h=I2.copy();x=[0]*4
  for k in range(geo.shape[nu]):x[nu]=k;h=h@U[geo.lk[tuple(x),nu]]
  a=np.array([(np.trace(p@h)/(2j)).real for p in S]);axes.append(a)
 a=max(axes,key=np.linalg.norm);return a/np.linalg.norm(a) if np.linalg.norm(a)>1e-8 else None

def tree_transport(geo,U,y):
 # Non-wrapping deterministic positive-coordinate tree path, unchanged by wrap updates.
 x=[0]*4;h=I2.copy()
 for nu in range(4):
  for k in range(y[nu]):h=h@U[geo.lk[tuple(x),nu]];x[nu]+=1
 return h

def seam_update(geo,U,mu,R):
 out=U.copy()
 for i,(x,nu) in enumerate(geo.lkeys):
  if nu!=mu or x[mu]!=geo.shape[mu]-1:continue
  y=geo.nb(x,mu);T=tree_transport(geo,U,y);out[i]=renorm(U[i]@dag(T)@R@T)
 return out

def layer_axes(geo,U,mu):
 # Select same transverse direction on all mu-layers by max minimum noncentral norm.
 # Every factor is an untouched non-mu link; branch, axis sign and transports
 # therefore identical on reverse proposals. Polyakov eigenaxes transform covariantly.
 choices=[]
 for nu in range(4):
  if nu==mu:continue
  arr=[]
  for t in range(geo.shape[mu]):
   x=[0]*4;x[mu]=t;h=I2.copy()
   for k in range(geo.shape[nu]):x[nu]=k;h=h@U[geo.lk[tuple(x),nu]]
   arr.append(np.array([(np.trace(p@h)/(2j)).real for p in S]))
  choices.append(arr)
 arr=max(choices,key=lambda aa:min(np.linalg.norm(v) for v in aa));norms=[np.linalg.norm(v) for v in arr]
 return [v/n for v,n in zip(arr,norms)] if min(norms)>1e-8 else None

def transverse_transport(geo,U,y,mu):
 x=[0]*4;x[mu]=y[mu];h=I2.copy()
 for nu in range(4):
  if nu==mu:continue
  for k in range(y[nu]):h=h@U[geo.lk[tuple(x),nu]];x[nu]+=1
 return h

def distributed_update(geo,U,mu,axes,theta):
 out=U.copy();angle=theta/geo.shape[mu]
 rot=[np.cos(angle)*I2+1j*np.sin(angle)*np.einsum('a,aij->ij',n,S) for n in axes]
 for i,(x,nu) in enumerate(geo.lkeys):
  if nu!=mu:continue
  y=geo.nb(x,mu);T=transverse_transport(geo,U,y,mu)
  out[i]=renorm(U[i]@dag(T)@rot[y[mu]]@T)
 return out

def gauge_block(geo,U,V,P,logs,rng,beta,steps,toron_prob=.005,toron_step=.5,toron_mode='seam'):

 """K_g^steps, fixed number of reversible random-scan gauge-only transitions."""
 U=U.copy();V=V.copy();P=P.copy();logs=logs.copy();ac=[0,0,0,0];tr=[0,0,0,0];toron_axes=[0,0,0];toron_axis_trials=[0,0,0]
 for _ in range(steps):
  mode=rng.choice(4,p=((1-toron_prob-.00001)/2,(1-toron_prob-.00001)/2,.00001,toron_prob));tr[mode]+=1
  if mode==0:
   e=rng.integers(len(U));old=U[e].copy();U[e]=renorm(old@rand_r(rng,.001));inds=geo.incident[e];pp=[geo.face(U,j) for j in inds];new=np.array([logplaquette(p,V[j],beta) for p,j in zip(pp,inds)]);diff=new.sum()-logs[inds].sum()
   if math.log(rng.uniform())<diff:P[inds]=pp;logs[inds]=new;ac[0]+=1
   else:U[e]=old
  elif mode==1:
   j=rng.integers(len(V));v=renorm(V[j]@rand_r(rng,.0014));new=logplaquette(P[j],v,beta)
   if math.log(rng.uniform())<new-logs[j]:V[j]=v;logs[j]=new;ac[1]+=1
  elif mode==2:
   u=np.array([haar(rng) for _ in U]);v=np.array([haar(rng) for _ in V]);p=geo.all_faces(u);new=np.array([logplaquette(x,y,beta) for x,y in zip(p,v)])
   if math.log(rng.uniform())<new.sum()-logs.sum():U,V,P,logs=u,v,p,new;ac[2]+=1
  else:
   # Product-Haar-preserving coherent right multiplication of all direction-mu links.
   # Axis mixture fixed independently of U: 80% fixed Cartan axis, 20% isotropic.
   mu=int(rng.integers(4));kind=int(rng.uniform()>=.8)
   if toron_mode in ('seam','distributed'):
    layers=layer_axes(geo,U,mu) if toron_mode=='distributed' and kind==0 else None
    theta=rng.uniform(-toron_step,toron_step)
    if layers is not None:
     kind=2;u=distributed_update(geo,U,mu,layers,theta)
    else:
     axis=root_axis(geo,U,mu) if kind==0 else None
     if axis is None:kind=1;axis=rng.normal(size=3)
     n=axis/np.linalg.norm(axis);R=np.cos(theta)*I2+1j*np.sin(theta)*np.einsum('a,aij->ij',n,S);u=seam_update(geo,U,mu,R)
   else:
    n=np.array([0.,0.,1.]) if kind==0 else rng.normal(size=3)
    n/=np.linalg.norm(n);theta=rng.uniform(-toron_step,toron_step)/geo.shape[mu]
    R=np.cos(theta)*I2+1j*np.sin(theta)*np.einsum('a,aij->ij',n,S);u=U.copy()
    for i,(x,nu) in enumerate(geo.lkeys):
     if nu==mu:u[i]=renorm(U[i]@R)
   toron_axis_trials[kind]+=1
   p=geo.all_faces(u);new=np.array([logplaquette(x,y,beta) for x,y in zip(p,V)])
   if math.log(rng.uniform()) < new.sum()-logs.sum():U,P,logs=u,p,new;ac[3]+=1;toron_axes[kind]+=1
 return U,V,P,logs,ac,tr,toron_axes,toron_axis_trials
class FractionalAction:
 def __init__(self,geo,H,m=.95,sign_degree=400,power_degree=None):
  self.geo=geo;self.H=H;self.m=m;self.sd=sign_degree;self.calls=0
  a,b=.5,169.;self.center=(a+b)/2;self.half=(b-a)/2
  self.coef=chebinterpolate(lambda t:1/np.sqrt(self.center+self.half*t),self.sd)
  self.es=2080*(10/11)**self.sd;self.delta=(1-m*m)*self.es/2;self.q=1-m*m+self.delta+1e-12 # extra exact-real slack; NOT floating proof
  assert self.q<.5
  self.pd=max(15,math.ceil(math.log(1e-14*(1-self.q))/math.log(self.q)-1)) if power_degree is None else power_degree
  self.coef_p=[1.]
  for k in range(1,self.pd+1):self.coef_p.append(self.coef_p[-1]*(k-.75)/k)
 def T(self,v):return (self.H@(self.H@v)-self.center*v)/self.half
 def sign(self,v):
  self.calls+=1;q=np.zeros_like(v);r=np.zeros_like(v)
  for c in self.coef[:0:-1]:p=2*self.T(q)-r+c*v;r,q=q,p
  return self.H@(self.T(q)-r+self.coef[0]*v)
 def B(self,v): # I - Atilde=(1-m²)(2I−ΓS−SΓ)/4
  ch=self.geo.ch;return (1-self.m*self.m)*(2*v-ch*self.sign(v)-self.sign(ch*v))/4
 def tv_bound(self):
  # P approximates tilde A^-1/4, sign model error via eigenvalue perturbation.
  eps_abs=self.q**(self.pd+1)/(1-self.q);eps=eps_abs*(1+self.delta)**.25
  B=self.geo.n*(-math.log1p(-eps)-math.log1p(-self.delta/(self.m*self.m))/4)
  return dict(sign_exact_real_error=self.es,A_error=self.delta,binomial_relative_error=eps,log_unnormalized_density_error=B,ideal_model_TV_bound=math.tanh(B),q=self.q,sign_degree=self.sd,power_degree=self.pd)
class LazyAction:
 def __init__(self,model,phi):self.model=model;self.phi=phi;self.v=phi.copy();self.k=0;self.qsum=0.;self.imag=0.;self.norm=np.linalg.norm(phi)
 def bound(self):
  if self.k==self.model.pd:return 0.
  c=self.model.coef_p[self.k+1]
  # c_j decreasing, norm of B <= q. Finite remainder <= infinite geometric tail.
  return c*self.norm*np.linalg.norm(self.v)*self.model.q/(1-self.model.q)
 def advance(self):
  if self.k>=self.model.pd:return
  self.k+=1;self.v=self.model.B(self.v);z=self.model.coef_p[self.k]*np.vdot(self.phi,self.v)
  self.qsum+=z.real;self.imag=max(self.imag,abs(z.imag))

def accept_lazy(old,new,rng):
 logu=math.log(rng.uniform())
 while True:
  bo,bn=old.bound(),new.bound();diff=new.qsum-old.qsum
  if logu < -diff-bo-bn:return True, min(-diff-bo-bn-logu,1e9),old.k,new.k
  if logu > -diff+bo+bn:return False, min(logu+diff-bo-bn,1e9),old.k,new.k
  if old.k==old.model.pd and new.k==new.model.pd:return logu<-diff,abs(logu+diff),old.k,new.k
  if bn>=bo and new.k<new.model.pd:new.advance()
  else:old.advance()

def holonomy_traces(geo,U):
 out=[]
 for mu in range(4):
  vals=[]
  for x in geo.sites:
   if x[mu]!=0:continue
   y=list(x);h=I2.copy()
   for k in range(geo.shape[mu]):y[mu]=k;h=h@U[geo.lk[tuple(y),mu]]
   vals.append(np.trace(h).real/2)
  out.append(float(np.mean(vals)))
 return out

def run(shape,seed,beta,m,steps,blocks,holonomy=0.,archive=None,toron_prob=.005,toron_step=.5,toron_mode='seam',gauge_scramble=False):
 t=time.monotonic();rng=np.random.default_rng(seed);geo=Geometry(shape);U=np.array([(np.cos(holonomy*(mu+1)/4)*I2+1j*np.sin(holonomy*(mu+1)/4)*S[2])@rand_r(rng,.00017) for x,mu in geo.lkeys]);V=np.array([I2.copy() for _ in geo.pkeys]);
 if gauge_scramble:
  frames={x:haar(rng) for x in geo.sites};U=np.array([frames[x]@U[j]@dag(frames[geo.nb(x,nu)]) for j,(x,nu) in enumerate(geo.lkeys)]);V=np.array([frames[x]@V[j]@dag(frames[x]) for j,(x,mu,nu) in enumerate(geo.pkeys)])
 P=geo.all_faces(U);logs=np.array([logplaquette(p,v,beta) for p,v in zip(P,V)]);assert np.all(np.isfinite(logs))
 phi=(rng.normal(size=geo.n)+1j*rng.normal(size=geo.n))/np.sqrt(2);model=FractionalAction(geo,geo.H(U),m);current=LazyAction(model,phi);theory=model.tv_bound();events=[];snapshots=[];init_holonomy=holonomy_traces(geo,U)
 for b in range(blocks):
  # Independent pCN kernel reversible against standard complex Gaussian. Q=P−I correction.
  eta=(rng.normal(size=geo.n)+1j*rng.normal(size=geo.n))/np.sqrt(2);prop_phi=np.sqrt(.75)*phi+.5*eta;prop=LazyAction(model,prop_phi)
  pa,pm,po,pn=accept_lazy(current,prop,rng)
  if pa:phi,current=prop_phi,prop
  # Reversible gauge-only block, followed by exact (ideal finite-polynomial) pseudofermion correction.
  UU,VV,PP,ll,local_accept,local_trials,toron_axes,toron_axis_trials=gauge_block(geo,U,V,P,logs,rng,beta,steps,toron_prob,toron_step,toron_mode)
  model2=FractionalAction(geo,geo.H(UU),m);prop=LazyAction(model2,phi);ga,gm,go,gn=accept_lazy(current,prop,rng)
  calls_old=model.calls;calls_new=model2.calls
  if ga:U,V,P,logs,model,current=UU,VV,PP,ll,model2,prop
  cap=max(np.linalg.norm(p-I2,2) for p in P);assert cap<1/120
  recomputed=np.array([logplaquette(p,v,beta) for p,v in zip(geo.all_faces(U),V)]);assert np.max(abs(recomputed-logs))<1e-7
  if archive is not None:snapshots.append((U.copy(),V.copy(),phi.copy()))
  events.append(dict(block=b,pseudofermion_accepted=pa,gauge_block_accepted=ga,pseudofermion_lazy_degrees=[po,pn],gauge_lazy_degrees=[go,gn],pseudofermion_decision_margin=pm,gauge_decision_margin=gm,local_accept=local_accept,local_trials=local_trials,toron_axis_accept=toron_axes,toron_axis_trials=toron_axis_trials,holonomy_traces=holonomy_traces(geo,U),sign_calls_old=calls_old,sign_calls_proposed=calls_new,plaquette_mean=float(np.mean([np.trace(p).real/2 for p in P])),max_plaquette_chord=float(cap),imag_quadratic=float(current.imag)))
 if archive is not None:np.savez_compressed(archive,U=np.array([x[0] for x in snapshots]),Vaux=np.array([x[1] for x in snapshots]),phi=np.array([x[2] for x in snapshots]),lkeys=np.array([(*x,mu) for x,mu in geo.lkeys]),pkeys=np.array([(*x,mu,nu) for x,mu,nu in geo.pkeys]),shape=np.array(shape),mass=np.array([m]),beta=np.array([beta]),seed=np.array([seed]),holonomy=np.array([holonomy]))
 return dict(shape=shape,dimension=geo.n,seed=seed,initial_holonomy=holonomy,initial_holonomy_traces=init_holonomy,toron_prob=toron_prob,toron_step=toron_step,toron_mode=toron_mode,gauge_scramble=gauge_scramble,beta=beta,mass=m,steps_per_block=steps,theory=theory,events=events,seconds=time.monotonic()-t,warning='positive-mass approximate target; exact-real lazy MH not certified floating, no massless target or mixing inference')
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--shape',default='4,4,4,4');ap.add_argument('--mass',type=float,default=.95);ap.add_argument('--beta',type=float,default=6.);ap.add_argument('--steps',type=int,default=400);ap.add_argument('--blocks',type=int,default=2);ap.add_argument('--seeds',default='361,913');ap.add_argument('--overdisperse',type=float,default=.0);ap.add_argument('--archive-prefix',default=None);ap.add_argument('--toron-prob',type=float,default=.005);ap.add_argument('--toron-step',type=float,default=.5);ap.add_argument('--toron-mode',choices=['seam','coherent','distributed'],default='seam');ap.add_argument('--gauge-scramble',action='store_true');a=ap.parse_args()
 for i,seed in enumerate(map(int,a.seeds.split(','))):print(json.dumps(run(tuple(map(int,a.shape.split(','))),seed,a.beta,a.mass,a.steps,a.blocks,a.overdisperse*i,None if a.archive_prefix is None else a.archive_prefix+str(seed)+'.npz',a.toron_prob,a.toron_step,a.toron_mode,a.gauge_scramble),sort_keys=True),flush=True)
