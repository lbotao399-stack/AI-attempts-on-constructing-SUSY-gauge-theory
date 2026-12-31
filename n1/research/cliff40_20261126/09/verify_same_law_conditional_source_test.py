"""Exact rational leading mixed scalar response, real precision and covariance."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
from functools import lru_cache
r=Random(143208)
N=8
one={0:F(1)}; zero={}
def add(a,b):
 c=a.copy()
 for k,v in b.items():c[k]=c.get(k,F(0))+v
 return {k:v for k,v in c.items() if v}
def sc(a,w):return {k:w*v for k,v in a.items() if w*v}
def mul(a,b):
 c={}
 for i,u in a.items():
  for j,v in b.items():
   if i&j:continue
   n=sum((j&((1<<k)-1)).bit_count() for k in range(N) if i>>k&1)
   c[i|j]=c.get(i|j,F(0))+(-1)**n*u*v
 return {k:v for k,v in c.items() if v}
def sm(xs):
 a={}
 for b in xs:a=add(a,b)
 return a
def exp(a):
 assert a.get(0,0)==0
 y=one;p=one
 for j in range(1,N+1):
  p=sc(mul(p,a),F(1,j));y=add(y,p)
  if not p:break
 return y
def inv(a):
 assert a.get(0,0)==1
 z=add(one,sc(a,-1));p=one;y=one
 for _ in range(N):
  p=mul(p,z);y=add(y,p)
  if not p:break
 return y
def eye(n):return [[one if i==j else zero for j in range(n)] for i in range(n)]
def matmul(A,B):return [[sm(mul(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def trans(A):return [list(x) for x in zip(*A)]
def matadd(A,B):return [[add(x,y) for x,y in zip(a,b)] for a,b in zip(A,B)]
def matsc(A,c):return [[sc(x,c) for x in a] for a in A]
def matrix(a):return [[{0:x} if x else {} for x in v] for v in a]
@lru_cache(None)
def pairs(n):
 if n==0:return [(1,())]
 if n%2:return []
 out=[]
 for j in range(1,n):
  rest=[i for i in range(1,n) if i!=j]
  for s,p in pairs(n-2):out.append(((-1)**(j-1)*s,((0,j),)+tuple((rest[a],rest[b]) for a,b in p)))
 return out
def prod(xs):
 q=F(1)
 for x in xs:q*=x
 return q
def wick(a,G):
 z={}
 for I,c in a.items():
  ex=I&15; f=[i for i in range(4) if I>>(i+4)&1]
  v=sum(s*prod(G[f[i]][f[j]] for i,j in p) for s,p in pairs(len(f)))
  if v:z[ex]=z.get(ex,F(0))+c*v
 return {k:v for k,v in z.items() if v}
def odd():
 return {1<<i:F(r.randrange(-2,3),r.randrange(1,4)) for i in range(4)}
G=[[F(0),F(1),F(0),F(0)],[-F(1),F(0),F(0),F(0)],[F(0),F(0),F(0),F(1)],[F(0),F(0),-F(1),F(0)]]
Gm=matrix(G)
lam=[[{1<<(4+i):F(1)}] for i in range(4)]
for _ in range(120):
 C=[[F(2),F(1,3)],[F(1,3),F(1)]]
 Cm=matrix(C)
 L=[[odd(),odd()] for a in range(4)]; j=[[odd()] for a in range(4)]
 D=matmul(matmul(L,Cm),trans(L))
 X=matsc(matmul(Gm,D),-1); P=eye(4); S=P
 for n in range(1,5):P=matmul(P,X);S=matadd(S,P)
 Gd=matmul(S,Gm)
 b=matmul(trans(lam),L)
 q=sc(matmul(matmul(b,Cm),trans(b))[0][0],F(1,2))
 J=matmul(trans(lam),j)[0][0]
 Z=wick(exp(add(J,q)),G)
 k=matrix([[F(r.randrange(-3,4),2)],[F(r.randrange(-3,4),3)]])
 LC=matmul(L,Cm)
 shift=matmul(trans(lam),matmul(LC,k))[0][0]
 got=mul(wick(exp(sm([J,q,shift])),G),inv(Z))
 my=matsc(matmul(matmul(trans(j),Gd),LC),-1)
 dc=matsc(matmul(matmul(trans(LC),Gd),LC),-1)
 assert dc==trans(dc)
 want=exp(add(matmul(my,k)[0][0],sc(matmul(matmul(trans(k),dc),k)[0][0],F(1,2))))
 assert got==want
print("PASS 120 actual odd/skew Wick mixed scalar source mean/covariance moments")

# Exact true conditional precision K_FF and marginal inverse Schur.
def numeric_inv(A):
 n=len(A)
 if n==0:return []
 B=[list(v)+[F(i==j) for j in range(n)] for i,v in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n) if B[j][i])
  B[i],B[j]=B[j],B[i]
  s=B[i][i];B[i]=[v/s for v in B[i]]
  for j in range(n):
   if j==i:continue
   w=B[j][i];B[j]=[x-w*y for x,y in zip(B[j],B[i])]
 return [v[n:] for v in B]
def mm(A,B):
 return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def block(A,I,J):return [[A[i][j] for j in J] for i in I]
def sub(A,B):return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
for _ in range(160):
 n=r.randrange(2,6)
 A=[[F(r.randrange(-3,4),2) for i in range(n)] for j in range(n)]
 K=mm(A,trans(A))
 for i in range(n):K[i][i]+=1
 C=numeric_inv(K);I=sorted(r.sample(range(n),r.randrange(1,n)));J=[i for i in range(n) if i not in I]
 CT=block(C,I,I);KI=numeric_inv(block(K,J,J));QT=numeric_inv(CT)
 assert QT==sub(block(K,I,I),mm(mm(block(K,I,J),KI),block(K,J,I)))
 assert KI==sub(block(C,J,J),mm(mm(block(C,J,I),QT),block(C,I,J)))
 D=mm(mm(block(C,range(n),I),QT),block(C,I,range(n)))
 E=sub(C,D);assert all(E[i][j]==0 and E[j][i]==0 for i in I for j in range(n))
print("PASS 160 true punctured precision and conditional residual Schur controls")

for _ in range(500):
 D=F(r.randrange(1,10),5);a,b,c,q=[F(r.randrange(-10,11),4) for _ in range(4)]
 assert a/D-b*c/D**2==(a*D-b*c)/D**2
 assert (a-q*b)*D-b*(c-q*D)==a*D-b*c
print("PASS 500 same scalar denominator and centered joint insertions")
