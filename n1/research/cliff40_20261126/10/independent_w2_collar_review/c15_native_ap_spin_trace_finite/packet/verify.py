from fractions import Fraction as F
from math import sqrt
def mm(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def tr(a): return list(map(list,zip(*a)))
def inv(a):
 n=len(a); z=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(a)]
 for j in range(n):
  k=next(i for i in range(j,n) if z[i][j]); z[j],z[k]=z[k],z[j]
  d=z[j][j]; z[j]=[x/d for x in z[j]]
  for i in range(n):
   if i!=j:
    d=z[i][j]
    if d: z[i]=[x-d*y for x,y in zip(z[i],z[j])]
 return [r[n:] for r in z]
n=12
T=[[F((1 if i<n-1 else -1) if j==(i+1)%n else 0) for j in range(n)] for i in range(n)]
C=[[sum(F(1 if 0<=3*k+r<n else -1) for r in (-1,0,1) if (3*k+r)%n==j) for j in range(n)] for k in range(4)]
P=mm(tr(C),C)
for D in (T,tr(T)):
 M=[[F(i==j)-D[i][j]+P[i][j]/3 for j in range(n)] for i in range(n)]
 X=inv(M)
 Y=mm(X,tr(C))
 assert mm(M,X)==[[F(i==j) for j in range(n)] for i in range(n)]
 assert sum(v*v for r in X for v in r)==F(596,81)<9
 assert sum(v*v for r in Y for v in r)==F(76,9)<9
 assert min(sum(x*x for x in r) for r in Y)==F(5,9)>F(11,15)**2
 assert max(sum(x*x for x in r) for r in X)==F(61,81)<1
 assert F(1,64)<F(1,54) and F(3,61)<F(1,15)
 assert 3*F(2,3)**2/(9*8)**2==F(1,3888)
 print('x_frob_sq',sum(v*v for r in X for v in r))
 print('y_frob_sq',sum(v*v for r in Y for v in r))
 print('Y row squares',[str(sum(x*x for x in r)) for r in Y])
 print('minY',min(sum(x*x for x in r) for r in Y))
 print('max row x',max(sum(x*x for x in r) for r in X))

