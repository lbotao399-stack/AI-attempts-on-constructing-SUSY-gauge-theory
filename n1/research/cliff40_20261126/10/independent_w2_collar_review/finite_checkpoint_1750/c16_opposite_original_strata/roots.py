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
 for d in order:
  for j in range(8):
   s=np.sign(end[:,d]-p[:,d]); p[s<0,d]-=1
   q=field[tuple((p%6).T)+(d,)].copy(); q[s==0]=I; q[s<0]*=sign
   v=mul(v,q);p[s>0,d]+=1
 return v
def connector(field,d):
 end=zero.copy();end[:,d]=3
 return mul(mul(path(field,zero,X),path(field,X,X+end)),path(field,end,X+end)*sign)


from itertools import permutations
O=list(product((0,),(-2,-1,0,1,2),(-1,0,1),(0,1))); order=(0,1,2,3); A=U.copy(); A[0,0,0,0,1]=I
def candidates(field):
 global order
 Z={}
 for d in (0,1,2):
  end=zero.copy()
  if d:end[:,d]=3
  for i,root in enumerate(O):Z[d,i]=mul(path(field,end+root,end)*sign,path(field,end+root,X+end))
 out=np.zeros((2,len(O),len(O),2))
 for d in (1,2):
  end=zero.copy();end[:,d]=3; V=path(field,X,X+end)
  for i in range(len(O)):
   L=mul(Z[0,i],V)
   for j in range(len(O)):
    Y=mul(L,Z[d,j]*sign);mu=(wt[:,None]*Y).sum(0);l=np.linalg.norm(mu)
    out[d-1,i,j]=l,mu[1]/l
 return out
b,a=candidates(U),candidates(A)
res=[]
for i,j,k in product(range(len(O)),repeat=3):
 ids=(i,j,k)
 if min(b[0,i,j,0],b[1,i,k,0],a[0,i,j,0],a[1,i,k,0])>.505:
  delta=a[0,i,j,1]*a[1,i,k,1]-b[0,i,j,1]*b[1,i,k,1]
  res.append((delta,ids))
print([(v,tuple(O[i] for i in ids)) for v,ids in sorted(res)[-6:]])
