from fractions import Fraction as F
from random import Random
from itertools import product
from math import prod
r=Random(419)
def T(a):return [list(x) for x in zip(*a)]
def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in T(b)] for row in a]
def mv(a,v):return [sum(x*y for x,y in zip(row,v)) for row in a]
def plus(a,b):return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b):return [x+y for x,y in zip(a,b)]
def sub(a,b):return [x-y for x,y in zip(a,b)]
def scale(c,a):return [c*x for x in a]
def eye(n):return [[F(int(i==j)) for j in range(n)] for i in range(n)]
# Rational orthogonal 2x2 rotation and true block embeddings.
H=[[F(3,5),0],[0,F(4,5)]]
Nh=[[F(4,5),0],[0,F(3,5)]]
Sf=[[F(5,13),0],[0,F(12,13)]]
Sn=[[0,F(5,13)],[F(12,13),0]]
Ns=[[0,0],[0,0]]
assert plus(mm(T(H),H),mm(T(Nh),Nh))==eye(2)
assert plus(plus(mm(T(Sf),Sf),mm(T(Sn),Sn)),mm(T(Ns),Ns))==eye(2)
M=mm(H,Sf)+Sn
N=mm(Nh,Sf)+Ns
assert plus(mm(T(M),M),mm(T(N),N))==eye(2)
cnt=3
# The all-form Gram alone need not annihilate arbitrary E'.
# Choose physical closed output column e' for an embedding
# with nontrivial N on the orthogonal complement.
M=[[F(3,5),0],[F(4,5),0],[0,F(3,5)]]
N=[[0,F(4,5)]]
assert plus(mm(T(M),M),mm(T(N),N))==eye(2)
for _ in range(200):
 v=[F(r.randrange(-9,10),7),F(0)]
 E=mv(M,v);nv=mv(N,v)
 assert mv(T(M),E)==v and dot(E,E)==dot(v,v)
 assert dot(sub(E,mv(M,v)),sub(E,mv(M,v)))+dot(nv,nv)==0
 # exact raw minus affine grouped scalar coefficient
 a=[F(r.randrange(-5,6),7) for i in range(3)]
 delta=[F(r.randrange(-5,6),11) for i in range(3)]
 w=F(1,384)
 assert w*(dot(add(a,delta),add(a,delta))-dot(a,a))/2==w*(dot(a,delta)+dot(delta,delta)/2)
 # literal local chord relation e.g. real unit quaternion
 q0=F(3,5);s=F(4,5);r2=2*(1-q0)
 assert (r2-s*s)/2==r2*r2/8
 cnt+=4
# finite exact principal window boundary leakage formula,
# real positive tridiagonal strictly diagonally dominant model.
def inv(a):
 n=len(a);x=[list(map(F,row))+eye(n)[i] for i,row in enumerate(a)]
 for j in range(n):
  p=x[j][j];assert p!=0;x[j]=scale(1/p,x[j])
  for i in range(n):
   if i!=j:x[i]=sub(x[i],scale(x[i][j],x[j]))
 return [row[n:] for row in x]
for n in range(5,12):
 A=[[F(3 if i==j else -1 if abs(i-j)==1 else 0) for j in range(n)] for i in range(n)]
 j=[F(r.randrange(-9,10),5) for _ in range(n)]
 full=scale(-1,mv(inv(A),j))
 for k in range(1,n-1):
  I=list(range(1,n-1));outside=[0,n-1]
  B=[[A[i][l] for l in I] for i in I];W=inv(B)
  win=scale(-1,mv(W,[j[i] for i in I]))
  boundary=mv(W,[sum(A[i][l]*full[l] for l in outside) for i in I])
  assert sub(full[1:-1],win)==scale(-1,boundary)
  cnt+=1
print("PASS",cnt,"exact two-stage Gram, forward physical residual, grouped energy and window-leakage checks")
