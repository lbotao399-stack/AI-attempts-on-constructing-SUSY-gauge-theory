"""Literal donor half-overlap q=-Trsc sign H/2. Momentum-space sign Hessian.
External link Fourier convention at midpoint with B=ad(i sigma3/2) (tr B^2=-2).
No interacting measure. Quadrature over free BZ; AP finite grid for allowed external momenta.
"""
import numpy as np, itertools as it, sys
from math import pi
G=np.array([[[0,0,0,-1j],[0,0,-1j,0],[0,1j,0,0],[1j,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],[[0,0,-1j,0],[0,0,0,1j],[1j,0,0,0],[0,-1j,0,0]],[[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]],complex)
I=np.eye(4,dtype=complex);Gamma=np.diag([1,1,-1,-1]).astype(complex)
assert np.max(abs(Gamma-G[0]@G[1]@G[2]@G[3]))==0
def spec(k):
 w=3-np.sum(np.cos(k),axis=-1); v=np.sin(k)
 h=Gamma@(w[:,None,None]*I+1j*np.einsum('nm,mab->nab',v,G))
 e=np.sqrt(w*w+np.sum(v*v,axis=-1))
 s=h/e[:,None,None]
 return e,[(I-s)/2,(I+s)/2]
def vert(k,p,mu):
 # H(out=k+p,in=k), midpoint link phase and color generator omitted.
 ell=k[:,mu]+p[mu]/2
 return Gamma@(np.cos(ell)[:,None,None]*G[mu]-1j*np.sin(ell)[:,None,None]*I)
def ordered(k,p,q,mu,nu):
 # incoming k -> first q in direction nu -> then p in direction mu; no same-link H2 here.
 E=[spec(k+p+q),spec(k+q),spec(k)]
 a,b=vert(k+q,p,mu),vert(k,q,nu)
 total=np.zeros(len(k),complex)
 for r,s,t in it.product(range(2),repeat=3):
  inds=(r,s,t)
  if r==s==t:continue
  minority=1 if sum(inds)==1 else 0
  j=inds.index(minority); l,m=[n for n in range(3) if n!=j]
  x=[(2*inds[n]-1)*E[n][0] for n in range(3)]
  d=2*(2*minority-1)/((x[j]-x[l])*(x[j]-x[m]))
  mat=E[0][1][r]@a@E[1][1][s]@b@E[2][1][t]
  total+=d*np.trace(mat,axis1=1,axis2=2)
 return total
def hessian(shape,p,q,mu,nu,batch=4096):
 assert mu!=nu
 p,q=np.array(p),np.array(q);sampler=it.product(*[(2*pi*(np.arange(n)+.5)/n) for n in shape])
 s=0j; count=0
 while True:
  k=np.array(list(it.islice(sampler,batch)))
  if not len(k):break
  # Color trace -2 times overall -1/2 = +1.
  s+=sum(ordered(k,p,q,mu,nu)+ordered(k,q,p,nu,mu));count+=len(k)
 return s/count
def main():
 for N in [8,12,16,24,32]:
  for delta in ([.08,.04,.02] if N>=24 else [.08]):
   p=(delta,0,0,0);q=(0,0,delta,0);z=hessian((N,)*4,p,q,1,3)
   expected=1/(2*pi*pi)
   print('BZ',N,delta,'H/pq',z/delta**2,'relative',z.real/(delta**2*expected)-1,flush=True)
 # Finite-lattice exact periodic external modes, AP internal. Additive gauge (longitudinal) and index identity.
 shape=(4,4,4,4); p=(pi/2,0,0,0);q=(0,0,pi/2,0)
 z=hessian(shape,p,q,1,3);sw=hessian(shape,q,p,3,1)
 lp=hessian(shape,p,q,0,3);lq=hessian(shape,p,q,1,2)
 zero=hessian(shape,p,tuple(-x for x in p),1,3)
 print('finite AP',shape,'H',z,'exchange',sw-z,'longitudinal',lp,lq,'index',zero)
 assert abs(sw-z)<1e-13 and max(abs(lp),abs(lq),abs(zero))<1e-13
if __name__=='__main__': main()
