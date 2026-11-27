"""Independent interval-by-error-budget evaluator; no full factor."""
from decimal import Decimal as C, localcontext
from fractions import Fraction as Ff
from itertools import combinations
import numpy as np
from math import sqrt
def qmul(a,b):
 w,x,y,z=a; t,j,k,l=b
 return w*t-x*j-y*k-z*l,w*j+x*t+y*l-z*k,w*k+y*t+z*j-x*l,w*l+z*t+x*k-y*j
def qinv(a):return(a[0],-a[1],-a[2],-a[3])
def exact_tables(j,geo,dirs=(0,0,1)):
 with localcontext() as ctx:
  ctx.prec=70
  Z=C(0);I=(C(1),Z,Z,Z)
  e=C(1)/200;c=(1-e*e)/(1+e*e);s=2*e/(1+e*e)
  c16=((1+((1+(C(1)/2).sqrt())/2).sqrt())/2).sqrt()
  s16=(1-c16*c16).sqrt()
  q=I
  for _ in range(j):q=qmul(q,(c16,Z,Z,s16))
  n=C(sum(v*v for v in dirs)).sqrt(); q=(q[0],*(q[3]*C(v)/n for v in dirs))
  tab=[I,(c,s,Z,Z),(c,-s,Z,Z),(c,Z,s,Z),q]
  R=[]
  for w,x,y,z in tab:
   v=(x,y,z); cross=((Z,-z,y),(z,Z,-x),(-y,x,Z))
   R.append([[float((2*w*w-1 if a==b else 0)+2*v[a]*v[b]+2*w*cross[a][b]) for b in range(3)] for a in range(3)])
  field=np.zeros((1296,4),np.int64);field[:,1]=1;field[:,2]=3;field[geo[0][:,0]==2,1]=2;field[648,0]=4
  nxt,prv=geo[1:]; the=np.arange(1296)
  Q={}
  def vec(word):
   if word not in Q:
    v=I
    for l in word:v=qmul(v,tab[l] if l>=0 else qinv(tab[-l]))
    Q[word]=v[1:]
   return Q[word]
  fs=np.zeros((1296,6,3))
  for l,(a,b) in enumerate(combinations(range(4),2)):
   words=[]
   st=[(a,1),(b,1),(a,-1),(b,-1)]
   for k in range(4):
    x=the; vv=[]
    for d,h in st[k:]+st[:k]:
     if h<0:x=prv[x,d];vv.append(-field[x,d])
     else:vv.append(field[x,d]);x=nxt[x,d]
    words.append(np.stack(vv,axis=1))
   for x in range(1296):
    vv=[vec(tuple(t[x])) for t in words]
    fs[x,l]=[float(sum(v[i] for v in vv)/2) for i in range(3)]
  return np.array(R)[field],fs
def residual(X,ro,geo,pp,m,rhs):
 assert X.shape==rhs.shape and np.max(np.abs(X.real))<.25 and np.max(np.abs(X.imag))<.25
 out=(4+m)*X
 for a in range(4):
  for h in range(2):
   if h:
    y=geo[2][:,a];r=ro[y,a].transpose(0,2,1).copy()
    if a==0:r[geo[0][:,0]==0]*=-1
   else:
    y=geo[1][:,a];r=ro[:,a].copy()
    if a==0:r[geo[0][:,0]==5]*=-1
   W=(r[:,None,:,0,None]*X[y,:,0,None,:]+r[:,None,:,1,None]*X[y,:,1,None,:])+r[:,None,:,2,None]*X[y,:,2,None,:]
   S=pp[2*a+h]
   for s in range(4):
    ix=np.flatnonzero(S[s])
    if len(ix)==0:continue
    d=S[s,ix[0]]*W[:,ix[0]]
    if len(ix)==2:d=d+S[s,ix[1]]*W[:,ix[1]]
    assert len(ix)<=2
    out[:,s]-=d
 out-=rhs
 rms=float(np.linalg.norm(out.reshape(-1,12)))
 assert rms<2e-14
 return 1.1e-11
Nfix=2**60
def fix(M):
 return np.vectorize(lambda x:round(Ff(float(x))*Nfix),otypes=[object])(M.real),np.vectorize(lambda x:round(Ff(float(x))*Nfix),otypes=[object])(M.imag)
def mul(A,B):
 a,b=A;c,d=B
 return a@c-b@d,a@d+b@c
def signed_mark(X,R,F,geo,G,B):
 S=np.einsum('pi,pab->iab',F[0,3:],B[3:]).transpose(1,0,2).reshape(12,4)
 assert np.linalg.norm(S)<.001
 P=X.reshape(1296,4,3,4,3)
 Y=[]
 for t in (2,3):
  xx=np.flatnonzero(geo[0][:,0]==t);yy=geo[1][xx,0]
  R0=R[xx,0]
  delta=np.einsum('xij,xpj->xpi',R0,F[yy])-F[xx]
  L=np.einsum('xpi,pab,bc->xaic',delta,B,G[0]).transpose(1,0,3,2).reshape(4,-1)
  dp=(np.einsum('xij,xbjdq->xbidq',R0,P[yy])-P[xx]).reshape(-1,12)
  assert np.linalg.norm(L)<2.6 and np.linalg.norm(dp)<2
  ar,ai=mul(mul(fix(L),fix(dp)),fix(S))
  sg=(1,1,-1,-1);Y.append(-sum(sg[k]*ar[k,k] for k in range(4)))
 return Ff(Y[0]-Y[1],2*Nfix**3)
