import numpy as np,sys
I=1j
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]
Z=np.zeros((2,2),complex);Id2=np.eye(2,dtype=complex)
G=np.array([np.block([[Z,-1j*a],[1j*a,Z]]) for a in sig]+[np.block([[Z,Id2],[Id2,Z]])])
Id=np.eye(4,dtype=complex)
n=np.array([-1j,-1,0,0]);m=np.array([0,0,1j,-1]);pn=np.array([1j/2,-1/2,0,0]);pm=np.array([0,0,-1j/2,-1/2])
def gam(x):return np.einsum('...i,ijk->...jk',x,G)
LIM=(1,2)
def indices():
 return [(i,j) for i in range(LIM[0]+1) for j in range(LIM[1]+1)]
class J:
 __array_priority__=10000
 def __init__(self,a):self.a=a
 @staticmethod
 def C(x):
  x=np.asarray(x,dtype=complex)
  return J({(0,0):x})
 @staticmethod
 def make(x):return x if isinstance(x,J) else J.C(x)
 def __add__(self,o):
  o=J.make(o); z=self.a.copy()
  for k,v in o.a.items():z[k]=z[k]+v if k in z else v
  return J(z)
 __radd__=__add__
 def __neg__(self):return J({k:-v for k,v in self.a.items()})
 def __sub__(self,o):return self+(-J.make(o))
 def __rsub__(self,o):return -self+o
 def op(self,o,m):
  o=J.make(o);z={}
  for (i,j),a in self.a.items():
   for (k,l),b in o.a.items():
    d=(i+k,j+l)
    if d[0]>LIM[0] or d[1]>LIM[1]:continue
    v=a@b if m else a*b
    z[d]=z[d]+v if d in z else v
  return J(z)
 def __mul__(self,o):return self.op(o,False)
 def __rmul__(self,o):return J.make(o).op(self,False)
 def __matmul__(self,o):return self.op(o,True)
 def ana(self,f,df,d2f,d3f):
  x=self.a[(0,0)];h=J({k:v for k,v in self.a.items() if k!=(0,0)})
  z=J.C(f(x));z=z+h*df(x)
  if LIM[0]+LIM[1]>=2:z=z+h*h*d2f(x)/2
  if LIM[0]+LIM[1]>=3:z=z+h*h*h*d3f(x)/6
  return z
 def sin(self):return self.ana(np.sin,np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x))
 def cos(self):return self.ana(np.cos,lambda x:-np.sin(x),lambda x:-np.cos(x),np.sin)
 def sqrt(self):return self.ana(np.sqrt,lambda x:1/(2*np.sqrt(x)),lambda x:-1/(4*x**1.5),lambda x:3/(8*x**2.5))
 def inv(self):return self.ana(lambda x:1/x,lambda x:-1/x**2,lambda x:2/x**3,lambda x:-6/x**4)
 def __truediv__(self,o):
  return self*(o.inv() if isinstance(o,J) else 1/o)
 def fn(self,f):return J({k:f(v) for k,v in self.a.items()})
def scal(s):return s.fn(lambda v:v[...,None,None])
def gJ(s):return s.fn(gam)
def gammaDot(p):return gJ(p)
def evH(k,q0,d,e):
 global LIM
 degrees=[0,1,2];dirs=[pm,pm,pn];slots=[3,3,2]
 dd,ee=degrees[d],degrees[e];LIM=(dd,ee)
 qa={(0,0):q0};la={(0,0):np.zeros(4,complex)}
 if dd:qa[1,0]=dirs[d]
 if ee:la[0,1]=dirs[e]
 q=J(qa);l=J(la);p=q+l+k;r=q+k
 pn2=(p*p).fn(lambda a:a.sum(axis=-1));rn2=(r*r).fn(lambda a:a.sum(axis=-1))
 sn=k@n;sm=k@m;K=(k*k).sum(axis=1)
 vg=-1j*(sn[:,None]*m-sm[:,None]*n)/K[:,None]
 cN=-1j*sn;cM=-1j*sm;sN=1j*p.fn(lambda a:a@n)
 b=G[:,1,slots[e]]
 resp=-(gJ(p)@gam(b)@gJ(r)@gam(vg))/scal(pn2*rn2)
 z2=resp.fn(lambda a:a[:,2,slots[d]]);z3=resp.fn(lambda a:a[:,3,slots[d]])
 z=(-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)/6 if {d,e}=={1,2} else z2*cN/6
 return (-1j)**(dd+ee)*z.a.get((dd,ee),np.zeros(len(k),complex))
def evG(k,q0,d,e):
 global LIM
 dirs=[pm,pm,pn];slots=[3,3,2];LIM=(d,e)
 q=J({(0,0):q0,**({(1,0):dirs[d]} if d else {})});l=J({(0,0):np.zeros(4,complex),**({(0,1):dirs[e]} if e else {})});p=q+l+k;pg=l+k
 K=(k*k).sum(axis=1);sn=k@n;sm=k@m;G0=-1j*(sn[:,None]*m-sm[:,None]*n)/K[:,None]
 cN=-1j*sn;cM=-1j*sm;sN=1j*p.fn(lambda a:a@n);b=G[:,1,slots[e]]
 M=J.C(-(n*(b@m)-m*(b@n)))-1j*(((l+2*k).fn(lambda a:a@b)).fn(lambda a:a[...,None])*G0+2*l*(G0@b)[:,None]-2*(l*G0).fn(lambda a:a.sum(axis=-1)).fn(lambda a:a[...,None])*b)
 den=(p*p).fn(lambda a:a.sum(axis=-1))*(pg*pg).fn(lambda a:a.sum(axis=-1))
 resp=1j*(gJ(p)@gJ(M))/scal(den)
 z2=resp.fn(lambda a:a[:,2,slots[d]]);z3=resp.fn(lambda a:a[:,3,slots[d]])
 z=(-z2*cN*cM+z3*cN*cN-z3*sN*cN+z2*sN*cM)/6 if {d,e}=={1,2} else z2*cN/6
 return (-1j)**(d+e)*z.a.get((d,e),np.zeros(len(k),complex))
def total(k,q0):
 return sum(evH(k,q0,d,e)+evG(k,q0,d,e) for d,e in [(1,2),(2,1),(0,2),(2,0)])
if __name__=='__main__':
 k=np.array([[1.,2.,3.,4.],[1.,1.,1.,1.],[4.,3.,2.,1.]])
 K=(k*k).sum(axis=1);A=(k[:,:2]**2).sum(axis=1)/K;B=1-A
 H=2*(2*A-1)*(8*A*B-1)/(3*K*K)
 print('sample',H,total(k,np.zeros(4)),total(k,np.ones(4)/2),total(k[:,[2,3,0,1]],np.ones(4)/2))
 assert np.max(np.abs(total(k,np.zeros(4))))<1e-12
 for N in map(int,sys.argv[1:]):
  L=2*N+1;sm=0;idx=np.arange(L**4)
  for off in range(0,len(idx),4096):
   j=idx[off:off+4096];k=np.stack([(j//L**a)%L-N for a in range(4)],axis=1).astype(float);k=k[(k!=0).any(axis=1)]
   sm+=total(k,np.ones(4)/2).sum()
  print('cube radius',N,'E',sm/(2*np.pi)**4,flush=True)
