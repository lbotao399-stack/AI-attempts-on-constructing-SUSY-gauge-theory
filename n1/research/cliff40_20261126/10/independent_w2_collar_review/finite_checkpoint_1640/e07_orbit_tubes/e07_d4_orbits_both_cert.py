import e07_homogeneous_pattern as Fp
import sympy as s
from itertools import combinations
i=s.I; pi=s.pi; R=s.Rational
G=[s.Matrix([[s.sympify(complex(z)).nsimplify() if False else int(z.real)+i*int(z.imag) for z in row]for row in m]) for m in Fp.G]
B=[G[a]*G[b]for a,b in combinations(range(4),2)]
P=[(s.eye(4)-h*g)/2 for g in G for h in (1,-1)]
def qmul(a,b):
 w,x,y,z=a; t,j,k,l=b
 return (w*t-x*j-y*k-z*l,w*j+x*t+y*l-z*k,w*k+y*t+z*j-x*l,w*l+z*t+x*k-y*j)
def inv(a):return(a[0],-a[1],-a[2],-a[3])
I=(1,0,0,0)
def qu(ax,h):
 q=[R(9999,10001),0,0,0];q[ax]=R(200*h,10001); assert sum(x*x for x in q)==1;return tuple(q)
def rot(q):
 w,x,y,z=q; v=s.Matrix([x,y,z])
 return (2*w*w-1)*s.eye(3)+2*v*v.T+2*w*s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
def exact(tt):
 U=[[I,qu(1,1),qu(2,1),I] for _ in range(6)];
 for t in tt:U[t][1]=qu(1,-1)
 arcs=[[rot(q) for q in row] for row in U]
 D=s.eye(72)*(4-R(1,5184))
 for t in range(6):
  p=slice(12*t,12*(t+1)); q=(t+1)%6; j=slice(12*q,12*(q+1))
  for d in [1,2,3]:
   D[p,p]-=s.kronecker_product(P[2*d],arcs[t][d])+s.kronecker_product(P[2*d+1],arcs[t][d].T)
  sign=-1 if t==5 else 1
  D[p,j]-=sign*s.kronecker_product(P[0],arcs[t][0]);D[j,p]-=sign*s.kronecker_product(P[1],arcs[t][0].T)
 def leaf(t,steps):
  z=I
  for d,h in steps:
   if h<0:
    if d==0:t=(t-1)%6
    z=qmul(z,inv(U[t][d]))
   else:
    z=qmul(z,U[t][d])
    if d==0:t=(t+1)%6
  return z
 def clov(t,a,b):
  st=[(a,1),(b,1),(a,-1),(b,-1)]
  leaves=[leaf(t,st[j:]+st[:j]) for j in range(4)]
  return s.Matrix([sum(z[c] for z in leaves)/2 for c in [1,2,3]])
 F=[[clov(t,a,b) for a,b in combinations(range(4),2)] for t in range(6)]
 _,numer=Fp.evaluate(tt,1,-R(1,100),1)
 xn=numer.reshape(72,12)
 X=s.Matrix([[R(float(z.real))+i*R(float(z.imag)) for z in row] for row in xn])
 rhs=s.zeros(72,12);rhs[:12,:]=s.eye(12)
 res=D*X-rhs
 # independent exact dyadic/rational true AP reduced residual with no SVD.
 rho=30*max(abs(s.re(z))+abs(s.im(z)) for z in res)
 assert rho<R(1,10**13)
 S=s.zeros(12,4)
 for j in range(3):
  ss=sum((F[0][k][j]*B[k] for k in range(3,6)),s.zeros(4))
  for d in range(4):
   for c in range(4):S[3*d+j,c]=ss[d,c]
 J=[]
 for t in (2,3):
  l=s.zeros(4,12)
  for j in range(3):
   ell=sum(((F[t+1][k][j]-F[t][k][j])*B[k]*G[0]for k in range(6)),s.zeros(4))
   for a in range(4):
    for b in range(4):l[a,3*b+j]=ell[a,b]
  J.append(-s.trace(G[0]*l*(X[12*(t+1):12*(t+2),:]-X[12*t:12*(t+1),:])*S))
 center=s.re((J[0]-J[1])/2)
 # P0 spatial sum exact by translational homogeneity. Gap≥.5−8*.04>.166.
 error=2444*6*rho
 print(tt,float(center),float(rho),float(error),flush=True)
 print(tt,float(center),float(rho),float(error),flush=True)
 return center,error
for pattern in ((0,), (0,1,2)):
 A=[exact(tuple((t+j)%6 for j in pattern)) for t in range(6)]
 lo=sum(c-e for c,e in A)/6; hi=sum(c+e for c,e in A)/6
 if len(pattern)==1:assert R(-3,10**9)<lo<=hi<R(-25,10**10)
 else:assert R(13,10**9)<lo<=hi<R(16,10**9)
 print("PASS", pattern,float(lo),float(hi),flush=True)
