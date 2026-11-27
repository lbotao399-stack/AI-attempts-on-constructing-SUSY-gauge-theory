from fractions import Fraction as F
from itertools import product
import numpy as np
def mul(x,y):
 a,b=x;c,d=y
 return a*c+3*b*d,a*d+b*c
def div(x,y):
 a,b=y
 z=mul(x,(a,-b)); d=a*a-3*b*b
 return z[0]/d,z[1]/d
def greens(m):
 sc=[F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2)]
 ss=[1-c*c for c in sc]
 tc=[(F(0),F(1,2)),(F(0),F(0)),(F(0),F(-1,2))]
 ts=[F(1,4),F(1),F(1,4)]
 R=list(product((-1,0,1),repeat=2))
 A={r:[[F(0),F(0)] for _ in range(3)] for r in R}
 for i,j,k in product(range(6),repeat=3):
    a=m+4-sc[i]-sc[j]-sc[k]; s=ss[i]+ss[j]+ss[k]
    for cm,t in zip(tc,ts):
      w=(a,-cm[1]); D=mul(w,w); D=(D[0]+s+t,D[1])
      for r0,r1 in R:
        c=cm if r0 else (F(1),F(0))
        ds=sc[i] if r1 else 1
        nums=(mul(mul(w,c),(ds,F(0))),(r0*t*ds,F(0)),(r1*ss[i]*c[0],r1*ss[i]*c[1]))
        for u,nu in enumerate(nums):
         x,y=div(nu,D); A[r0,r1][u][0]+=2*x; A[r0,r1][u][1]+=2*y
 assert all(r[1]==0 for row in A.values() for r in row)
 return {k:tuple(a[0]/1296 for a in row) for k,row in A.items()}
def H(m):
 G=greens(m)
 I=np.eye(4,dtype='object')
 g0=np.diag([1,1,-1,-1]).astype(object)
 g1=np.array([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]],dtype=object)
 x=(0,0); y=(1,0); w=(0,1)
 P=lambda g,s:(I+s*g)*F(1,2)
 def B(u,v):
  a,b,c=G[u[0]-v[0],u[1]-v[1]]
  return a*I+b*g0+c*g1
 ell=G[1,0][0]-G[1,0][1]
 n=2/(1+2*ell)
 def Bq(u,v,c):
    if c==0:return B(u,v)
    return B(u,v)-n*(B(u,x)@P(g0,-1)@B(y,v)+B(u,y)@P(g0,1)@B(x,v))
 M=np.zeros((24,24),dtype=object)
 for i,u in enumerate((x,w)):
  for j,v in enumerate((x,w)):
    for a in range(3):
      M[12*i+4*a:12*i+4*a+4,12*j+4*a:12*j+4*a+4]=Bq(u,v,a)
 def curvature(axis):
    J=np.zeros((3,3),dtype=object)
    a=(axis+1)%3;b=(axis+2)%3
    J[a,b]=-1;J[b,a]=1
    F1=np.zeros((24,24),dtype=object); F2=F1.copy()
    F1[:12,12:]=-2*np.kron(J,P(g1,-1)); F1[12:,:12]=2*np.kron(J,P(g1,1))
    F2[:12,12:]=-4*np.kron(J@J,P(g1,-1)); F2[12:,:12]=-4*np.kron(J@J,P(g1,1))
    A=M@F1
    assert np.trace(A)==0
    return F(1,2)*np.trace(M@F2-A@A)
 return ell,curvature(0),curvature(1)
t=H(-F(1,2592)); print(*map(float,t), "parallel-perp",float(t[1]-t[2]))

el,lpar,lper=t
assert -F(17,1000)<el<-F(16,1000)
dif=lpar-lper
assert F(345,10000)<dif<F(347,10000)
g=1/(F(1,2)-F(1,2592))
assert g+2*g*g/(1-2*abs(el))<11
r=F(1,256); e=F(1,10**6)
p=F(11,127)
assert 4*p/(1-p)<F(2,5)
rem=F(4,5)*(e/r)**4/(1-(e/r)**2)
assert dif/2-rem/e**2>F(13,1000)
assert dif/2+rem/e**2<F(21,1000)
assert 62*2*e<F(47,10000) # combined temporal+spatial predictor margin
kn=3968*F(7,10)*e
pn=22*e
wn=8*(e+3*e*e)
lower=F(34,100)*(1-kn)*(1-pn)**4*(1-wn)
upper=F(58,100)/(1-kn)*(1+pn)**4/(1-wn)
assert F(338,1000)<lower<upper<F(583,1000)
print("PASS exact relative-orientation nonflat Pf curvature, now positive slice interval",float(lower),float(upper))

