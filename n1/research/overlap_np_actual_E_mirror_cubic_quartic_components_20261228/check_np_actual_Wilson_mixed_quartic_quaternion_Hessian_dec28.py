from fractions import Fraction as F
from random import Random
from itertools import product
r=Random(4)
def qm(a,b):
 w,x,y,z=a; W,X,Y,Z=b
 return(w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def pm(a,b):
 out={}
 for (i,j),x in a.items():
  for (k,l),y in b.items():
   if i+k>2 or j+l>2:continue
   q=qm(x,y); t=out.get((i+k,j+l),(0,0,0,0))
   out[i+k,j+l]=tuple(u+v for u,v in zip(t,q))
 return out
def exp(p,u,parallel):
 X={(1,0):(0,p,0,0),(0,1):(0,u,0,0) if parallel else (0,0,u,0)}
 z={(0,0):(F(1),0,0,0)};out=z.copy()
 for n in range(1,5):
  z=pm(z,X);z={k:tuple(F(v,n) for v in a) for k,a in z.items()}
  for k,a in z.items():out[k]=tuple(u+v for u,v in zip(out.get(k,(0,0,0,0)),a))
 return out
for _ in range(128):
 p=[r.randrange(-4,5) for j in range(4)];u=[r.randrange(-4,5) for j in range(4)]
 P=sum(p)
 for parallel in [True,False]:
  z={(0,0):(F(1),0,0,0)}
  for a,b in zip(p,u):z=pm(z,exp(a,b,parallel))
  actual=-2*z.get((2,2),(0,0,0,0))[0]
  if parallel:expected=-F(P*P,2)*sum(u)**2
  else:
   expected=F(0)
   for i,j in product(range(4),repeat=2):
    if i==j:
     q=P-p[i];m=-F(p[i]**2,6)-F(q*q,2)-F(p[i]*q,3)
    else:
     s,t=sorted([i,j]);q=P-p[i]-p[j]-2*sum(p[s+1:t])
     m=-F(p[i]**2+p[j]**2,6)-F(q*q,2)
    expected+=u[i]*u[j]*m
  assert actual==expected,(p,u,parallel,actual,expected)
print('PASS256 exact quaternion stationary direct Wilson quartic Hessian identities')
