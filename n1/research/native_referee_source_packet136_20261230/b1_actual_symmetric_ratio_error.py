from fractions import Fraction as F
from random import Random
rng=Random(1023)
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]
def mul(A,B):return [[sum(a*b for a,b in zip(r,s)) for s in zip(*B)] for r in A]
def sm(c,A):return [[c*a for a in r] for r in A]
def tr(A):return [list(t) for t in zip(*A)]
def inv(A):
    n=len(A);U=[r[:] +s[:] for r,s in zip(A,eye(n))]
    for i in range(n):
        p=next(p for p in range(i,n) if U[p][i]);U[i],U[p]=U[p],U[i]
        z=U[i][i];U[i]=[a/z for a in U[i]]
        for p in range(n):
            if p==i:continue
            z=U[p][i];U[p]=[a-z*b for a,b in zip(U[p],U[i])]
    return [r[n:] for r in U]
checks=0;noncomm=0
for n in range(4,11):
 for r in range(1,(n+1)//2):
  for _ in range(10):
   B=[[F(0) for j in range(n)] for i in range(n)]
   for i in range(n):
    B[i][i]=F(rng.randrange(1,4))
    for d in (-1,1):
      B[i][(i+d)%n]=F(rng.randrange(-2,3),3)
   A=add(mul(tr(B),B),eye(n));Ai=inv(A)
   d=lambda i,j:min((i-j)%n,(j-i)%n)
   R=[[F(0) for j in range(n)] for i in range(n)]
   for j in range(n):
      win=[i for i in range(n) if d(i,j)<=r]
      H=inv([[A[i][k] for k in win] for i in win]);k=win.index(j)
      for p,i in enumerate(win):R[i][j]=H[p][k]
   D=sub(mul(A,R),eye(n));C=sm(F(1,2),add(R,tr(R)));E=sub(mul(A,C),eye(n))
   companion=mul(mul(A,tr(D)),Ai)
   assert E==sm(F(1,2),add(D,companion))
   assert companion==sub(mul(A,tr(R)),eye(n))
   noncomm+=E!=sm(F(1,2),add(D,tr(D)))
   j=[[F(rng.randrange(-3,4),2)] for i in range(n)]
   abar=sm(-1,mul(tr(R),j));assert add(mul(A,abar),j)==sm(-1,mul(companion,j))
   # Check weighted both row and column prices, using e^{ρd}=2^d exactly.
   def wn(M):
       W=[[abs(a)*2**d(i,j) for j,a in enumerate(row)] for i,row in enumerate(M)]
       return max(max(map(sum,W)),max(map(sum,zip(*W))))
   assert wn(E)<=F(1,2)*(1+wn(A)*wn(Ai))*wn(D)
   checks+=1
print('PASS actual periodic centered windows:',checks,'cases; E≠sym(D) in',noncomm)
