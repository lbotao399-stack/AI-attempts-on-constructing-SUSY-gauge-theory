"""Outward scalar Clifford determinant q' for all fine9 pPLACEHOLDER aliases. No spectral matrix derivative."""
import numpy as np,itertools as it,time,os
from pathlib import Path
key=os.environ.get("PKEY","1010");bits=np.array(list(map(int,key)))
ns={}
prefix=Path('cert_q_principal_fine9_dec27.py').read_text().split('import runpy')[0].replace('den=18','den=24').replace('range(36)','range(48)').replace('%36','%48');exec(prefix,ns)
R=ns['R'];sin=ns['sin'];cos=ns['cos'];AX=1;L=3
n=np.array(list(it.product(range(2,48,4),repeat=4)));N=len(n)
def h(n):
 s=sin(n);w=3-cos(n).sum(axis=1);return [w]+[s[:,j]for j in range(4)],(w.sq()+s.sq().sum(axis=1)).sqrt()
hin,e=h(n);hp={0:sin(n[:,AX]),AX+1:cos(n[:,AX])}
def eps(p):
 return (-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5))
def setup(k):
 # ordered first k, second -k, internal midpoint n-k
 mid,em=h(n-k);theta=n-k//2;st=sin(theta);ct=cos(theta)
 den=e+em
 w=R(-2)*(R(1)/den.sq()+R(1)/(e*den))/(e.sq()*em)
 return mid,st,ct,w
def ordered(D,mu,nu):
 mid,st,ct,w=D
 u={0:st[:,mu],mu+1:ct[:,mu]};v={0:st[:,nu],nu+1:ct[:,nu]}
 out=R(0)
 for a,b,d in it.product(hp,u,v):
  if len({a,b,d})<3:continue
  c,f=[i for i in range(5)if i not in [a,b,d]]
  out=out+hp[a]*u[b]*v[d]*(mid[c]*hin[f]-mid[f]*hin[c])*eps([a,b,c,d,f])
 return (out*w).sum()
def q(k):
 a=setup(k);b=setup(-k);Q=np.zeros((4,4,2))
 for mu,nu in it.combinations(range(4),2):
  x=(ordered(a,mu,nu)+ordered(b,nu,mu))/R(L*N)
  Q[mu,nu]=[x.lo,x.hi];Q[nu,mu]=[-x.hi,-x.lo]
 return Q
ls=np.array(list(it.product(range(-1,2),repeat=4)));qs=[];t=time.time()
for a in ls:
 k=4*bits+16*a;Q=q(k);qs.append(Q)
 if len(qs)%10==0: print('alias',a,'time',time.time()-t,flush=True)
Q=np.array(qs)
# Independently compare earlier full 4x4 q interval and floating full-grid values.
d=np.load('q_scalar_fft_fine12_dec27.npz');k=(bits+4*ls)%12;old=d['Aq'][tuple(k.T)];actual=bits+4*ls;signed=(actual+6)%12-6;ph=(-1.)**((actual-signed)//12);old*=ph[:,:,None]*ph[:,None,:]
delta=np.maximum(Q[...,0]-old,old-Q[...,1]);print('float covered max',delta.max(),'max width',(Q[...,1]-Q[...,0]).max(),flush=True)
assert delta.max()<1e-14
np.savez('cert_q_scalar_clifford_fine12_p'+key+'_bounds_dec27.npz',aliases=ls,Q=Q)
