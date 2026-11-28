import sys
from pathlib import Path
from hashlib import sha256
import numpy as np
ap=Path('/tmp/susy-near-zero-archive.FvCEaK')
for f,h in {
 'ward_sample.py':'888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d',
 'wilson_gauge.py':'fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'}.items():
 assert sha256((ap/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(ap))
from ward_sample import GAMMA, BIVECTOR
from wilson_gauge import curvature, geometry, adjoint
geo=geometry(6);ts=geo[0][:,0]
v=216; site=lambda x: np.ravel_multi_index(x,(6,)*4)
cl=np.einsum('pab,bc->pac',BIVECTOR,GAMMA[0])
gram=np.einsum('pab,qab->pq',cl.conj(),cl)
assert np.max(np.abs(gram-4*np.eye(6)))<1e-14
def stere(a,s):
 q=np.zeros(4);q[0]=(1-s*s)/(1+s*s);q[a]=2*s/(1+s*s);return q
for case in (2,4):
 U=np.zeros((6**4,4,4));U[:,:,0]=1;U[:,1]=stere(1,.005);U[:,2]=stere(2,.005)
 U[ts==case,1]=stere(1,-.005);U[site((5,0,0,0)),1]=stere(1,-.005)
 # Genuine non-axis p/r; paired antipodal b directions with large
 # deterministic stress angle, not used for any inequality.
 U[site((2,0,0,0)),3]=[.5,.5,.5,.5]
 U[site((4,3,0,0)),3]=[.5,.5,-.5,.5]
 for sgn in (-1,1):
  b=np.r_[np.cos(.001),sgn*np.sin(.001)*np.array([1,2,2])/3]
  U[site((5,0,0,0)),3]=b
  U[site((5,0,0,0)),0]=b
  f,_=curvature(U,geo);R=adjoint(U)
  C=np.zeros((4,6**4,4,3),dtype=complex)
  for t,wt in ((2,-.5),(3,.5)):
   jj=np.flatnonzero(ts==t); kk=geo[1][jj,0]
   ff=np.einsum('xij,xpj->xpi',R[jj,0],f[kk])-f[jj]
   A=np.einsum('xpi,pab->axbi',ff,cl)
   norm0=2*np.linalg.norm(ff)
   assert abs(np.linalg.norm(A)-norm0)<1e-12
   C[:,jj]-=wt*A
   C[:,kk]+=wt*np.einsum('axbi,xij->axbj',A,R[jj,0])
  assert np.linalg.norm(C)<26.06633
  print('native t2/t4 exact original source assembly, b antipode',case,sgn,float(np.linalg.norm(C)))
