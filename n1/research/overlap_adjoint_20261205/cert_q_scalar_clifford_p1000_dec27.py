"""Outward scalar Clifford determinant q' for all fine9 p1000 aliases. No spectral matrix derivative."""
import numpy as np,itertools as it,time,os
from pathlib import Path
ns={}
exec(Path('cert_q_principal_fine9_dec27.py').read_text().split('import runpy')[0],ns)
R=ns['R'];sin=ns['sin'];cos=ns['cos'];AX=1;L=3
n=np.array(list(it.product(range(2,36,4),repeat=4)));N=len(n)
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
 k=4*np.array([1,0,0,0])+12*a;Q=q(k);qs.append(Q)
 if len(qs)%10==0: print('alias',a,'time',time.time()-t,flush=True)
Q=np.array(qs)
# Independently compare earlier full 4x4 q interval and floating full-grid values.
d=np.load('q_profile_fine9_analytic_dec27.npz');lookup={tuple(a):x for a,x in zip(d['mom'],d['Q'])};k=(np.array([1,0,0,0])+3*ls+4)%9-4
kf=(4*np.array([1,0,0,0])+12*ls)*np.pi/18
old=np.array([lookup[tuple(a)]for a in k]);old=(-1j*np.exp(.5j*(kf[:,:,None]-kf[:,None,:]))*old).real
delta=np.maximum(Q[...,0]-old,old-Q[...,1]);print('float covered max',delta.max(),'max width',(Q[...,1]-Q[...,0]).max(),flush=True)
assert delta.max()<1e-14
prior=np.load('cert_q_principal_fine9_bounds_dec27.npz')['real'];cert=Q[40,2,3];print('principal scalar interval',cert,'previous',prior,flush=True)
assert cert[0]<=prior[1] and prior[0]<=cert[1] and cert[1]<0
np.savez('cert_q_scalar_clifford_p1000_bounds_dec27.npz',aliases=ls,Q=Q)
