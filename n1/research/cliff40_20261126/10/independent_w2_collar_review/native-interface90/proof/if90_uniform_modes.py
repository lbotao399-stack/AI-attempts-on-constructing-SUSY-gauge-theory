import math,numpy as np
from fractions import Fraction as Q
f=math.factorial;bc=math.comb
F=lambda z: np.longdouble(str(z))
def r(a,b):return F(a)/F(b)
def mat(h,L):
 g=[np.array([[F(1)]])]
 for n in range(24):
  T=np.zeros((n+2,n+2),dtype=np.longdouble)
  for i,j,k in ((0,0,(h-2)**2),(1,0,4*h-4),(0,1,4*h-4),(1,1,8)):T[i:i+n+1,j:j+n+1]+=k*g[-1]
  g.append(T)
 cap=24-L
 C=np.zeros((cap+1,cap+1),dtype=np.longdouble);K=C.copy()
 for n in range(L,25):
  p=Q(1)
  for j in range(1,L+1):p*=Q(j,2*j+1)
  for d in range((n-L)//2+1):
   m=L+2*d; q=n-m;T=np.zeros((cap+1,q+1),dtype=np.longdouble)
   for i in range(q+1):
    for a in range(i+d,cap-d+1):T[a,i]=r(bc(cap-i-2*d,a-i-d),bc(cap,a))
   z=F(p.numerator)/F(p.denominator)*r(bc(n,m)*2**L*64**d,4**n*f(n)*f(n+1))
   w=z*(T@g[q]@T.T);C+=w;K+=2*n*w
   p*=Q((m+1)*(m+2),(m+2-L)*(m+L+3))
 return C,K
def elev(X):
 n=X.shape[0]-1
 T=np.zeros((n+2,n+1),dtype=np.longdouble)
 for i in range(n+2):
  if i<=n:T[i,i]=r(n+1-i,n+1)
  if i>=1:T[i,i-1]=r(i,n+1)
 return T@X@T.T
def split(X,axis):
 Y=np.moveaxis(X,axis,0).copy();L=[];R=[]
 while len(Y)>0:
  L.append(Y[0]);R.append(Y[-1]);Y=(Y[:-1]+Y[1:])/2
 return np.moveaxis(np.stack(L),0,axis),np.moveaxis(np.stack(R[::-1]),0,axis)
def localize(X,Y,dep):
 C=[(X,Y,0,0)]
 for s in range(dep):
  D=[]
  for X,Y,i,j in C:
   x=split(X,0);y=split(Y,0)
   for a in range(2):
    xx=split(x[a],1);yy=split(y[a],1)
    for b in range(2):D.append((xx[b],yy[b],2*i+a,2*j+b))
  C=D
 return C
def rho(i,D):
 l=r(i,D);u=r(i+1,D);x=min(u,max(np.longdouble(.5),l))
 return np.sqrt(4*x*(1-x))
for hh in (6,2):
 x,xk=mat(hh,0)
 for l in (1,2):
  y,yk=mat(hh,l)
  for _ in range(l):y=elev(y);yk=elev(yk)
  p=(0,None);dk=(0,None)
  D=16
  for X,Y,i,j in localize(x,y,4):
   d=np.max(Y/X)*(rho(i,D)*rho(j,D))**l
   if d>p[0]:p=(d,(i,j))
  for X,Y,i,j in localize(x,yk,4):
   d=np.max(Y/X)*(rho(i,D)*rho(j,D))**l
   if d>dk[0]:dk=(d,(i,j))
  print(hh,l,'ratio',p,'raw k ratio',dk)
