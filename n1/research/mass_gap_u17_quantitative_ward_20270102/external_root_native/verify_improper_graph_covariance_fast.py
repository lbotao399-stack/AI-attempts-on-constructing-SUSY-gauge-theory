from fractions import Fraction as F
from random import Random
R=Random(329)
# Exact Gaussian rational pair arithmetic without symbolic simplification.
class C:
 def __init__(self,x=0,y=0):self.x=F(x);self.y=F(y)
 def __add__(self,b):
  b=b if isinstance(b,C) else C(b);return C(self.x+b.x,self.y+b.y)
 __radd__=__add__
 def __neg__(self):return C(-self.x,-self.y)
 def __sub__(self,b):return self+-b
 def __mul__(self,b):
  b=b if isinstance(b,C) else C(b);return C(self.x*b.x-self.y*b.y,self.x*b.y+self.y*b.x)
 __rmul__=__mul__
 def adj(self):return C(self.x,-self.y)
 def __truediv__(self,b):
  d=b.x*b.x+b.y*b.y;return self*b.adj()*C(1/d)
 def __bool__(self):return bool(self.x or self.y)
def eye(n):return [[C(i==j)for j in range(n)]for i in range(n)]
def rand(n,m):return [[C(F(R.randint(-3,3),7),F(R.randint(-3,3),11))for j in range(m)]for i in range(n)]
def add(A,B):return [[a+b for a,b in zip(x,y)]for x,y in zip(A,B)]
def neg(A):return [[-a for a in x]for x in A]
def sub(A,B):return add(A,neg(B))
def mm(A,B):return [[sum(a*b for a,b in zip(x,y))for y in zip(*B)]for x in A]
def adj(A):return [[a.adj()for a in x]for x in zip(*A)]
def zero(A):return not any(a for x in A for a in x)
def inv(A):
 n=len(A);B=[a+b for a,b in zip(A,eye(n))]
 for i in range(n):
  k=next(j for j in range(i,n)if B[j][i]);B[k],B[i]=B[i],B[k]
  d=B[i][i];B[i]=[a/d for a in B[i]]
  for j in range(n):
   if j!=i:
    d=B[j][i];B[j]=[a-d*b for a,b in zip(B[j],B[i])]
 return [a[n:]for a in B]
def proj(n):
 X=eye(n//2)+rand(n//2,n//2)
 return mm(mm(X,inv(mm(adj(X),X))),adj(X))
def diag(A,B):
 return [a+[C() for _ in B[0]] for a in A]+[[C() for _ in A[0]]+b for b in B]
def graph(P,H,B,T,idx):
 nf=len(P);nc=len(H)
 AF=[T[i][:nf]for i in idx];AG=[T[i][nf:]for i in idx]
 Q=sub(eye(nc),H)
 FB=mm(AF,B)
 Z=add(mm(mm(FB,P),adj(FB)),mm(mm(AG,Q),adj(AG)))
 return neg(mm(mm(mm(mm(Q,adj(AG)),inv(Z)),AG),H))
count=0;singular=0
for nf,nc in [(2,2),(4,2),(4,4),(6,4)]:
 for it in range(8):
  A=[[C(i==j)for j in range(nc//2)]for i in range(nf//2)] if it==0 else rand(nf//2,nc//2)
  S=diag(A,A)
  P=proj(nf);H=proj(nc);I=eye(nf);J=eye(nc);D=mm(mm(sub(I,P),rand(nf,nf)),P)
  T=[a+b for a,b in zip(I,S)]+[a+b for a,b in zip(adj(S),J)]
  idx=list(range(nf//2))+list(range(nf+nc//2,nf+nc));comp=[i for i in range(nf+nc)if i not in idx]
  assert zero(mm(D,D))
  assert zero(sub(mm(adj(add(I,D)),sub(I,adj(D))),I))
  try:
   Y=graph(P,H,add(I,D),T,idx);Y1=graph(sub(I,P),sub(J,H),sub(I,adj(D)),T,comp)
  except StopIteration:continue
  assert zero(add(Y1,adj(Y)))
  count+=1;singular+=it==0
assert count>=24 and singular>0
print(f'PASS {count} exact Gaussian-rational improper graph pairs, including {singular} singular full block T with nonsingular compressions.')
