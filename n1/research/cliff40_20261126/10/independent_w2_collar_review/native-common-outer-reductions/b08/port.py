import numpy as np
def pf(M):
 a=np.array(M,complex,copy=True); s=1+0j
 assert a.ndim==2 and a.shape[0]==a.shape[1] and len(a)%2==0
 for i in range(0,len(a),2):
  j=i+1+int(np.argmax(np.abs(a[i,i+1:])))
  if a[i,j]==0:return 0j
  if j!=i+1:
   a[[i+1,j],:]=a[[j,i+1],:];a[:,[i+1,j]]=a[:,[j,i+1]];s=-s
  p=a[i,i+1];s*=p
  b,c=a[i,i+2:],a[i+1,i+2:]
  a[i+2:,i+2:]-=(b[:,None]*c[None,:]-c[:,None]*b[None,:])/p
 return s
def compressed(g,b,h=None,c=None):
 k=len(g);I=np.eye(k)
 if h is None:return np.block([[g,I],[-I,b]])
 z=np.zeros_like(h)
 return np.block([[g,I,h],[-I,b,z],[-h.T,-z.T,c]])
