from fractions import Fraction as F
from itertools import product
def matmul(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def matpow(a,n):
 m=len(a);b=[[F(i==j) for j in range(m)] for i in range(m)]
 for _ in range(n):b=matmul(b,a)
 return b
def trace(a):return sum(a[i][i] for i in range(len(a)))
def adj(a):return list(map(list,zip(*a)))
ps=[[[F(1),0],[0,F(0)]], [[F(1,2),F(1,2)],[F(1,2),F(1,2)]],[[F(0),0],[0,F(1)]]]
I=[[F(1),0],[0,F(1)]]
cases=0
for m,N,k in product(range(1,7),[4,6,10],[1,2,3,4]):
 # two states in each translation phase 1,i,-1,-i; X block positive and
 # allowed diagonal rank-one cutoff does not generally commute with X.
 total=val=H=tail=tailP=F(0)
 for z,q in enumerate([F(0),F(1),F(2),F(1)]):
  X=[[F(2+k+z),F(z+1,5)],[F(z+1,5),F(1+k)]]
  assert X[0][0]*X[1][1]>X[0][1]**2
  PP=ps[(k+z)%3];assert matmul(PP,PP)==PP
  assert matmul(PP,X)!=matmul(X,PP)
  R=[[I[i][j]-PP[i][j] for j in range(2)] for i in range(2)]
  Y=matpow(X,N//2);XN=matmul(Y,Y)
  # Since |1−u|^(2m)=(2q)^m, rank projection HS trace is phase-independent
  # scalar times ||P X^(N/2)||², even though P does not commute X.
  PY=matmul(PP,Y)
  HS=trace(matmul(adj(PY),PY))
  assert HS==trace(matmul(PP,XN))
  total+=trace(XN);val+=q**m*trace(XN);H+=F(1,2**m)*(2*q)**m*HS
  tail+=q**m*trace(matmul(R,XN));tailP+=trace(matmul(R,XN))
 assert val==H+tail and 0<=tail<=2**m*tailP and total>0
 cases+=1
print(f'PASS {cases} independent actual finite-phase dense-annulus HS/positive tail identities with noncommuting X and P.')
