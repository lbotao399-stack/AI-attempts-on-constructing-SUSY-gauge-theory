import numpy as np
from itertools import product
from fractions import Fraction as F
I=np.eye(4,dtype='int64')
sx=np.array([[0,1],[1,0]],dtype='int64')
sy=np.array([[0,-1j],[1j,0]])
sz=np.diag([1,-1])
gams=[np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,np.eye(2,dtype='int64'))]
N=6**4; C=2**4; n=4*(N+C)
shape=(6,)*4
xs=list(product(range(6),repeat=4)); cs=list(product(range(2),repeat=4)); cy={x:i for i,x in enumerate(xs)}
scale=2**48
x=cy[(1,0,0,0)]; y=cy[(1,1,0,0)]
qi=[]; qj=[]; base=[]; deriv=[]
for j,c in enumerate(cs):
 for d in product((-1,0,1),repeat=4):
  u=tuple((3*a+b)%6 for a,b in zip(c,d)); qi.append(cy[u]); qj.append(j)
  base.append(-12 if c[0]==0 and d[0]==-1 else 12)
  k=sum(v!=0 for v in d)
  deriv.append(12//(k*(k-1)) if j==0 and d[:2]==(1,1) else 0)
qi=np.array(qi); qj=np.array(qj)
bc=np.array(base,dtype='int64'); dk=np.array(deriv,dtype='int64')
q=np.zeros((C,N),dtype='float64'); q[qj,qi]=bc/108
def qapply(q,X):
 return np.einsum("ac,cbk->abk",q,X)
gams=np.array(gams)
symbols=[]
for k in xs:
 M=4*I.astype(complex)
 for ax,g in enumerate(gams):
  r=np.exp((2*k[ax]+(ax==0))*np.pi*1j/6)
  M-=(r*(I-g)+r.conjugate()*(I+g))/2
 symbols.append(M)
G=np.linalg.inv(np.array(symbols))
def green(Y,adj=False):
 phase=np.exp(-np.pi*1j*np.arange(6)/6).reshape((6,1,1,1,1,1))
 Z=np.fft.fftn(Y.reshape(shape+(4,-1))*phase,axes=(0,1,2,3)).reshape(N,4,-1)
 out=np.einsum("nij,njk->nik",G.conj().transpose(0,2,1) if adj else G,Z)
 return (np.fft.ifftn(out.reshape(shape+(4,-1)),axes=(0,1,2,3))*phase.conj()).reshape(N,4,-1)
qeye=(q.T[:,:,None,None]*I[None,None,:,:]).transpose(0,2,1,3).reshape(N,4,C*4)
def solve(rhs,adj=False):
 b=rhs[:N]; c=rhs[N:]; R=green(qeye,adj).reshape(N*4,C*4)
 d=green(b,adj)
 S=np.eye(4*C)+qapply(q,R.reshape(N,4,-1)).reshape(4*C,4*C)
 v=np.linalg.solve(S,(qapply(q,d)-c).reshape(4*C,-1))
 u=d.reshape(N*4,-1)-np.einsum("ij,jk->ik",R,v,optimize=False)
 return np.concatenate((u.reshape(N,4,-1),v.reshape(C,4,-1)))
# Gaussian integer pairs; every returned coefficient retains a common denominator 108.
# This independent evaluator has no floating operations on candidates.
def cm(Icoef,X):
 R,J=Icoef
 Xr,Xi=X
 return R@Xr-J@Xi,R@Xi+J@Xr
def Mcoef(z,B):
 A=z*B
 return np.asarray(A.real,dtype='int64'),np.asarray(A.imag,dtype='int64')
def op(X,k=0,adj=False):
 R,J=X
 assert max(np.max(np.abs(A)) for A in X)<scale
 U,V=R[:N],J[:N]; bu,bv=R[N:],J[N:]
 if k==0:
  o=432*U.copy(); p=432*V.copy()
  for ax,g in enumerate(gams):
   for s in (-1,1):
    pos=np.roll(np.arange(N).reshape(shape),-s,axis=ax).ravel()
    mask=np.ones(shape,dtype='int64')
    if ax==0: mask[5 if s==1 else 0]=-1
    mask=mask.reshape(N,1,1)
    B=(I+(s if adj else -s)*(g.conj().T if adj else g))
    ar,ai=cm(Mcoef(-54,B),(U[pos],V[pos]))
    o+=mask*ar; p+=mask*ai
  oo=-108*bu.copy(); pp=-108*bv.copy()
 else:
  assert not adj
  o=np.zeros_like(U); p=np.zeros_like(V); oo=np.zeros_like(bu); pp=np.zeros_like(bv)
  o[x],p[x]=cm(Mcoef(-54*(4j)**k,I-gams[1]),(U[y],V[y]))
  o[y],p[y]=cm(Mcoef(-54*(-4j)**k,I+gams[1]),(U[x],V[x]))
 if k==0:
  o[qi]+=bc[:,None,None]*bu[qj]; p[qi]+=bc[:,None,None]*bv[qj]
  np.add.at(oo,qj,bc[:,None,None]*U[qi]); np.add.at(pp,qj,bc[:,None,None]*V[qi])
 elif k==1:
  d=(4*dk)[:,None,None]
  o[qi]+=d*bv[qj]; p[qi]-=d*bu[qj]
  np.add.at(oo,qj,-d*V[qi]); np.add.at(pp,qj,d*U[qi])
 else:
  d=(-16*dk)[:,None,None]
  o[qi]+=d*bu[qj]; p[qi]+=d*bv[qj]
  np.add.at(oo,qj,d*U[qi]); np.add.at(pp,qj,d*V[qi])
 return np.concatenate((o,oo)),np.concatenate((p,pp))
R=np.zeros((N+C,4,4),dtype='int64'); R[N]=I
rnd=lambda Z:tuple(np.rint(Y*scale).astype('int64') for Y in (Z.real,Z.imag))
v=rnd(solve(R))
u=rnd(solve(R,True))
av=op(v,1)
yhat=rnd(solve((av[0]+1j*av[1])/(108*scale)))
def residual(X,rhs,adj=False):
 r,t=op(X,adj=adj)
 return F(int(np.max(np.abs(r-rhs[0]))+np.max(np.abs(t-rhs[1]))),108*scale)
zero=np.zeros_like(R)
ev=residual(v,(108*scale*R,zero)); eu=residual(u,(108*scale*R,zero),True); ey=residual(yhat,av)
# Each column has n<73² complex coordinates. The single-column
# Euclidean residual is at most 73 times the max abs estimate above.
# A inverse norm <=17; A' norm <=8; A'' norm <=32.
dv=17*73*ev; du=17*73*eu; dy=17*(73*ey+8*dv)
print("candidate",ev,eu,ey, float(dv),float(du),float(dy))
assert max(dv,du,dy)<F(1,10**7)
def rd(X,Y):
 return F(sum(int(a)*int(b)+int(c)*int(d)
              for a,b,c,d in zip(X[0].ravel(),Y[0].ravel(),X[1].ravel(),Y[1].ravel())),108*scale**2)
approx=-6*(2*rd(u,op(yhat,1))-rd(u,op(v,2)))
# For each column exact ||u||,||v||<=17 and ||y||<=17*8*17.
# Account for all four columns and both charged colors.
error=24*(16*(du*(17*8*17+dy)+17*dy)+32*(du*(17+dv)+17*dv))
lo,hi=approx-error,approx+error
assert F(2526,1000)<lo<hi<F(2527,1000)
print("PASS exact direct residual upper bounds",ev,eu,ey)
print("certified interval inside (2.526,2.527); approximate",float(approx),"error <=",float(error))

