import numpy as np





sig=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
g0=np.diag([1,1,-1,-1]);g=[g0]+[np.block([[0*s,-1j*s],[1j*s,0*s]]) for s in sig];I=np.eye(4)
def skew(u):
 x,y,z=u;return np.array([[0,-z,y],[z,0,-x],[-y,x,0]])


def DD(q,i):
 t=q[0];J=skew(q[1:]);R=2*J@J+2*t*J
 return np.block([[np.zeros((12,12)),-np.kron((I-g[i])/2,R)],[-np.kron((I+g[i])/2,R.T),np.zeros((12,12))]])
def endpoints(t,S=(0,0,0),i=1):
 return [(t,*S),(t,*(np.asarray(S)+np.eye(3,dtype=int)[i-1]))]
def gp(t,S,i):
 Bs=[];Es=[]
 for j in range(1,4):
  if j==i:continue
  for x in endpoints(t,S,i):
   for sign in [-1,1]:
    z=np.array(x);z[j]+=sign
    Bs.append((tuple(z),g[i]@g[j],sign))
 for x in endpoints(t,S,i):Es.append((x,g[0]@g[i]))
 return Bs,Es
def sumgam(pins,q,factor=1):
 return np.hstack([np.kron(p[1],(factor*p[2]*q[1:]/4).reshape(1,3)) for p in pins])
def sumE(pins,q,factor=1):
 return np.hstack([np.kron(p[1],(factor*q[1:]/4).reshape(1,3)) for p in pins])
S=(0,0,0);A=endpoints(0,S,1); sb=gp(0,S,1)[0]; sp=[e[0]for e in sb]
def lin(n,i):
 J=skew(n)
 return np.block([[np.zeros((12,12)),-np.kron(I-g[i],J)],[np.kron(I+g[i],J),np.zeros((12,12))]])
def Gs(L,R,which):
 def inner(x,y):
  h,*z=np.array(x)-np.array(y);z=np.array(z);s=np.sign(h);k=abs(h)-100
  K=s*g[0]-I
  out=K if which==0 else -3./4*(z@z)*K + 2*sum((zi*gi for zi,gi in zip(z,g[1:])))
  return np.kron((2.**(-k))*out,np.eye(3))
 return np.block([[inner(x,y)for y in R]for x in L])
def asGI(a,scale=1):
 r=scale*a.real; i=scale*a.imag
 assert np.max(np.abs(r-np.rint(r)))==0 and np.max(np.abs(i-np.rint(i)))==0
 return np.rint(r).astype(np.int64),np.rint(i).astype(np.int64)
def gm(x,y):
 xx=max(int(np.max(abs(a)))for a in x); yy=max(int(np.max(abs(a)))for a in y)
 assert 2*x[0].shape[-1]*xx*yy<2**60
 return x[0]@y[0]-x[1]@y[1],x[0]@y[1]+x[1]@y[0]
def gpseq(*xs):
 w=xs[0]
 for v in xs[1:]:w=gm(w,v)
 return w
def scalar(x,y):
 xx=max(int(np.max(abs(a)))for a in x); yy=max(abs(int(v))for v in y)
 assert 2*xx*yy<2**60
 return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]
def series(typ,d,e,i,pinSign):
 B=endpoints(100+e,S,i)
 pins=gp(100+d,S,i)[0 if typ=='B' else 1]
 r=[p[0]for p in pins]
 rA0,AB0,BA0,Bs1,rs1=[asGI(a,8)for a in [Gs(r,A,0),Gs(A,B,0),Gs(B,A,0),Gs(B,sp,1),Gs(r,sp,1)]]
 val=np.zeros(2,dtype=np.int64)
 for n in np.r_[np.eye(3),-np.eye(3)]:
  AL=asGI(lin(n,1));src=asGI(sumgam(sb,np.r_[0.,n]).conj().T,4)
  for m in np.r_[np.eye(3),-np.eye(3)]:
   BL=asGI(lin(m,i)); pin=asGI(sumgam(pins,np.r_[0.,m],pinSign) if typ=='B' else sumE(pins,np.r_[0.,m],pinSign),4)
   Fb=gpseq(pin,rA0,AL,AB0,BL,Bs1,src)
   K=gpseq(BL,BA0,AL,AB0);tr=tuple(int(np.trace(v))for v in K)
   Fs=scalar(gpseq(pin,rs1,src),tr)
   F=(2*Fb[0]-Fs[0],2*Fb[1]-Fs[1]);assert np.all(F[1].diagonal()==0)
   diag=F[0].diagonal()
   val+=np.array([diag[:2].sum(),-diag[2:].sum()])
 scale=2*8**3*4**2
 assert np.all(val%scale==0)
 print(typ,d,e,i,pinSign,'exact sum before /36', val//scale)
for item in [('B',-1,-1,1,1),('E',-1,0,2,1),('B',0,0,2,1),('E',0,-1,1,-1),('E',1,0,2,-1)]:series(*item)
