from fractions import Fraction as F
import numpy as np
from math import isqrt
N=36; eta=F(1,20155392)
def matrix(u,shift=F(0)):
 a=(1-u*u)/(1+u*u);b=2*u/(1+u*u)
 c=a*a-b*b;s=2*a*b
 # W1+W2 at p2=0 in (y,z). x color decoupled with q seam trivial and has P12 mass.
 W=[[F(0)]*(2*N) for _ in range(2*N)]
 for x in range(N):
  W[2*x][2*x]=1+2*(x%2)-shift;W[2*x+1][2*x+1]=1-shift
  for i in range(2):
   for j in range(2):
    z=([ [c,-s],[s,c] ][i][j] if x==N-1 else F(i==j))/2
    y=(x+1)%N
    W[2*x+i][2*y+j]-=z;W[2*y+j][2*x+i]-=z
 return W
if __name__=='__main__':
 for z in (400,500,650,750,850,1000,1300,1600,2000,2500):
  e=np.linalg.eigvalsh(np.array(matrix(F(1,z)),float))[0]
  print(z,e,e/float(eta))
def ldl(W):
 from math import lcm
 # Bareiss exact fraction-free Sylvester test, clearing entire common positive denominator.
 den=lcm(*(v.denominator for row in W for v in row))
 A=[[int(v*den) for v in row] for row in W]
 n=len(A); last=1
 for k in range(n-1):
  d=A[k][k]
  if d<=0:return False
  for i in range(k+1,n):
   for j in range(i,n):
    num=d*A[i][j]-A[k][i]*A[k][j]
    x,r=divmod(num,last);assert not r
    A[i][j]=A[j][i]=x
  last=d
 return A[-1][-1]>0
if __name__=='__main__':
 for k in (1000,1300,1340,1350):
  s=F(500,10**10)
  ok=ldl(matrix(F(1,k),s))
  print('exact a0≥5e-8',k,ok)
