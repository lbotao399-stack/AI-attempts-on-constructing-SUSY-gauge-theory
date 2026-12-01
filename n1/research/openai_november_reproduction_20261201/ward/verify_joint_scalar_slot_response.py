from fractions import Fraction as F
from itertools import product
def tr(A):
 return sum(A[i][i] for i in range(len(A)))
def tp(A): return list(zip(*A))
def mul(A,B):
 return [[sum(a*b for a,b in zip(row,col)) for col in tp(B)] for row in A]
def add(A,B):
 return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def d(x):
 return [[a if i==j else 0 for j in range(len(x))] for i,a in enumerate(x)]
def inner(A,B): return tr(mul(tp(A),B))
ct=0
for t in range(1,9):
 a,b,c=F(t+5),F(1,t+1),F(t+2)
 S=[[a,b],[b,c]]
 iS=[[c/(a*c-b*b),-b/(a*c-b*b)],[-b/(a*c-b*b),a/(a*c-b*b)]]
 U=[[F(t,3),F(1,2)],[F(1,2),F(2,t)]]
 H=d([F(1,2),F(1,3)])
 K=mul(H,H); Q=d([F(3,5),F(14,6)]); Kq=mul(Q,K)
 mix=lambda A: add(mul(mul(U,A),S),mul(mul(S,A),U))
 T=mul(mul(S,K),S); Tz=mul(mul(S,Kq),S); Tm=mix(K); Tzm=mix(Kq)
 for j in range(2):
  e=[[F(i==j)] for i in range(2)]
  f=mul(iS,e)
  m=2*mul(U,iS)[j][j]
  assert inner(f,mul(Tm,f))/inner(f,mul(T,f))==m
  assert inner(f,mul(Tzm,f))/inner(f,mul(T,f))==m*Q[j][j]
  ct+=2
 for p,q in product(range(2),repeat=2):
  B=[[p+1,t+q],[t*t+q,F(q+1,p+2)]]
  L=mul(mul(H,S),B); Lm=mul(mul(H,U),B)
  G=inner(B,mul(T,B)); Gz=inner(B,mul(Tz,B))
  Gm=inner(B,mul(Tm,B)); Gzm=inner(B,mul(Tzm,B))
  assert G==inner(L,L)
  assert Gz==inner(L,mul(Q,L))
  assert Gm==2*inner(L,Lm)
  assert Gzm==2*inner(mul(Q,L),Lm)
  rhs=2*(inner(mul(Q,L),Lm)-Gz/G*inner(L,Lm))/G
  assert Gzm/G-Gz*Gm/G**2==rhs
  ct+=5
print(f'{ct} exact noncommuting physical-slot quotient and mixed-response checks')
