import numpy as np
from itertools import product
U=np.fromfile('/tmp/ward-heavy-anchor-pins.kwAtUx/fields/810019.f64',dtype='<f8').reshape((6,6,6,6,4,4))
U=U/np.sqrt(np.sum(U*U,axis=-1))[...,None]
X=np.array(list(product(range(-4,5),repeat=4))); n=len(X); zero=np.zeros_like(X); I=np.array([1,0,0,0],float)
weights=np.array([1,4,10,16,19,16,10,4,1])
wt=np.prod(weights[X+4],axis=1)/81**4
assert np.isclose(wt.sum(),1)
sign=np.array([1,-1,-1,-1])
def mul(a,b):
 return np.c_[a[:,0]*b[:,0]-np.sum(a[:,1:]*b[:,1:],axis=1),
 a[:,:1]*b[:,1:]+b[:,:1]*a[:,1:]+np.cross(a[:,1:],b[:,1:])]
def path(field,st,end):
 v=np.tile(I,(n,1));p=st.copy()
 for d in range(4):
  for j in range(8):
   s=np.sign(end[:,d]-p[:,d]); p[s<0,d]-=1
   q=field[tuple((p%6).T)+(d,)].copy(); q[s==0]=I; q[s<0]*=sign
   v=mul(v,q);p[s>0,d]+=1
 return v
def connector(field,d):
 end=zero.copy();end[:,d]=3
 return mul(mul(path(field,zero,X),path(field,X,X+end)),path(field,end,X+end)*sign)
for name,field in [('before',U),('after',U.copy())]:
 if name=='after':field[(0,0,0,0,1)]=I
 for d in (1,2):
  Y=connector(field,d); mean=(wt[:,None]*Y).sum(0)
  w=wt*np.exp(Y[:,0]); score=(w[:,None]*Y[:,1:]).sum(0)/w.sum()
  print(name,d,'mean',mean,'norm',np.linalg.norm(mean),'score',score,'tagzero',Y[n//2])
