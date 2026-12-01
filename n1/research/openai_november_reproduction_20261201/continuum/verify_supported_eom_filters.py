from fractions import Fraction as Q
from itertools import product

def trans(A): return tuple(zip(*A))
def mul(A,B): return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in trans(B)) for r in A)
def add(A,B): return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(A,B))
def scl(b,A): return tuple(tuple(b*x for x in r) for r in A)
def I(n):return tuple(tuple(Q(i==j) for i in range(n)) for j in range(n))
def mpow(A,n):
 p=I(len(A))
 for _ in range(n):p=mul(p,A)
 return p
def diag(d):return tuple(tuple(x if i==j else Q(0) for j in range(len(d))) for i,x in enumerate(d))
def invdiag(A):return diag(tuple(1/A[i][i] for i in range(len(A))))
def skew(s,t):return ((Q(0),s,0,0),(-s,Q(0),0,0),(0,0,Q(0),t),(0,0,-t,Q(0)))
def pf(A):return A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2]

cnt=0
for s,t in product((Q(0),Q(1,2),Q(2,3),Q(1)),repeat=2):
 A=skew(s,t); C=skew(-t,-s)
 QAA=mul(A,trans(A))
 assert mul(C,A)==scl(pf(A),I(4))
 assert mul(C,QAA)==mul(trans(QAA),C)
 R=((0,1,0,0),(-1,0,0,0),(0,0,0,1),(0,0,1,0))
 At=scl(-1,mul(mul(R,A),trans(R)))
 Qt=mul(At,trans(At))
 for j in range(1,8):
  r=mpow(add(I(4),scl(-Q(1,2),QAA)),j)
  rt=mpow(add(I(4),scl(-Q(1,2),Qt)),j)
  assert mul(r,trans(R))==mul(trans(R),rt)
  assert mul(mul(trans(r),C),r)==mul(C,mpow(r,2))
  cnt+=2
for b0,b1,b2,b3 in product((Q(3,4),Q(1),Q(5,4)),repeat=4):
 B=diag((b0,b1,b2,b3))
 U=((0,0,1,0),(0,0,0,1),(1,0,0,0),(0,1,0,0))
 D=add(B,scl(-1,U))
 P=diag(tuple(Q(b>=Q(5,4)) for b in (b0,b1,b2,b3)))
 L=add(I(4),scl(-1,P)); X=mul(invdiag(B),P); H=mul(U,X)
 for k in range(1,9):
  low=W=scl(0,I(4))
  for j in range(k):
   low=add(low,mul(L,mpow(H,j)))
   W=add(W,mul(X,mpow(H,j)))
  assert add(add(low,mpow(H,k)),mul(D,W))==I(4)
  cnt+=1
print(f'{cnt} exact EOM/reflection/high-travel checks including singular Pfaffians')
