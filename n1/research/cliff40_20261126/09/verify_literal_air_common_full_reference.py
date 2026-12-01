"""Exact original ticket/Pf-once, full odd nonlinear same-field Wick, raw shift fee."""
from fractions import Fraction as F
from random import Random
from functools import lru_cache
from itertools import product
r=Random(14320806)
nt=9; one={0:F(1)}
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
   s=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(nt) if i>>k&1)
   c[i|j]=c.get(i|j,F(0))+s*u*v
 return {k:v for k,v in c.items() if v}
def sm(xs):
 c={}
 for x in xs:c=add(c,x)
 return c
def exp(a):
 assert a.get(0,0)==0
 s=one;p=one
 for j in range(1,nt+1):
  p=sc(mul(p,a),F(1,j));s=add(s,p)
  if not p:break
 return s
def inv(A):
 n=len(A);B=[list(v)+[F(i==j) for j in range(n)] for i,v in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n) if B[j][i]);B[i],B[j]=B[j],B[i]
  q=B[i][i];B[i]=[a/q for a in B[i]]
  for j in range(n):
   if j==i:continue
   q=B[j][i];B[j]=[a-q*b for a,b in zip(B[j],B[i])]
 return [v[n:] for v in B]
@lru_cache(None)
def pairs(n):
 if n==0:return [(1,())]
 if n%2:return []
 out=[]
 for j in range(1,n):
  rest=[i for i in range(1,n) if i!=j]
  for s,p in pairs(n-2):
   out.append(((-1)**(j-1)*s,((0,j),)+tuple((rest[a],rest[b]) for a,b in p)))
 return out
def prod(xs):
 v=F(1)
 for x in xs:v*=x
 return v
def pf(A,I):
 return sum(s*prod(A[I[a]][I[b]] for a,b in p) for s,p in pairs(len(I)))
def wick(P,G):
 out={}
 for I,c in P.items():
  ex=I&31;fs=[i for i in range(4) if I>>(5+i)&1]
  v=c*pf(G,fs)
  if v:out[ex]=out.get(ex,F(0))+v
 return {k:v for k,v in out.items() if v}
def skew():
 A=[[F(0)]*4 for _ in range(4)]
 for i in range(4):
  for j in range(i):
   A[i][j]=F(r.randrange(-4,5),3);A[j][i]=-A[i][j]
 return A


# Same actual full source algebra, common dressed Wick independently evaluated.
def ma(A,B):return [[add(x,y) for x,y in zip(a,b)] for a,b in zip(A,B)]
def ms(A,w):return [[sc(x,w) for x in a] for a in A]
def mm(A,B):return [[sm(mul(A[i][k],B[k][j]) for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A):return [list(x) for x in zip(*A)]
def mat(A):return [[{0:v} if v else {} for v in a] for a in A]
def eye(n):return [[one if i==j else {} for j in range(n)] for i in range(n)]
def odd():return {1<<i:F(r.randrange(-3,4),3) for i in range(4) if r.randrange(2)}
def qlambda(D):return sm(sc(mul(mul(lam[i][0],lam[j][0]),D[i][j]),-1) for i in range(4) for j in range(i+1,4))
def wick_field(P,G,m):
 out={}
 for mask,c in P.items():
  ex=mask&31; term={ex:c}
  for i in range(4):
   if mask>>(5+i)&1:term=mul(term,add(lam[i][0],m[i][0]))
  for k,v in term.items():
   fields=[i for i in range(4) if k>>(5+i)&1]
   value={}
   for sign,ps in pairs(len(fields)):
    z=one
    for i,j in ps:z=mul(z,G[fields[i]][fields[j]])
    value=add(value,sc(z,sign))
   out=add(out,mul({k&31:v},value))
 return out
Aref=[[F(0),F(-1),F(0),F(0)],[F(1),F(0),F(0),F(0)],[F(0),F(0),F(0),F(-1)],[F(0),F(0),F(1),F(0)]]
Gref=inv(Aref); Gm=mat(Gref)
lam=[[{1<<(5+i):F(1)}] for i in range(4)]
C=mat([[F(2),F(1,3)],[F(1,3),F(1)]])
for _ in range(100):
 Lc=[[odd(),odd()] for i in range(4)]; Lx=[[odd(),odd()] for i in range(4)]
 Dx=mm(mm(Lx,C),tr(Lx));Dc=mm(mm(Lc,C),tr(Lc))
 jx=[[odd()] for i in range(4)];jc=[[odd()] for i in range(4)]
 qx=qlambda(Dx);qc=qlambda(Dc);Jx=mm(tr(lam),jx)[0][0];Jc=mm(tr(lam),jc)[0][0]
 X=ms(mm(Gm,Dc),-1); H=eye(4);P=H
 for n in range(4):P=mm(P,X);H=ma(H,P)
 Gc=mm(H,Gm);mc=mm(Gc,jc)
 A0=skew()
 while pf(A0,list(range(4)))==0:A0=skew()
 dA=qlambda(mat([[A0[i][j]-Aref[i][j] for j in range(4)] for i in range(4)]))
 cubic={(1<<2)|sum(1<<(5+i) for i in r.sample(range(4),3)):F(1,3)}
 mark={(1<<3)|(1<<4)|sum(1<<(5+i) for i in r.sample(range(4),2)):F(1,4)}
 Z=add(cubic,mark)
 direct=wick(exp(sm([dA,qx,Jx,Z])),Gref)
 # Also original mean Pf and Wick, prior to common rewrite.
 old=sc(wick(exp(sm([qx,Jx,Z])),inv(A0)),pf(A0,list(range(4)))/pf(Aref,list(range(4))))
 assert old==direct
 Rc=wick(exp(add(qc,Jc)),Gref)
 Hres=exp(sm([dA,add(qx,sc(qc,-1)),add(Jx,sc(Jc,-1)),Z]))
 got=mul(Rc,wick_field(Hres,Gc,mc))
 assert got==direct
print("PASS 100 exact full common R source-dependent covariance/mean, scalar Pf and nonlinear/marked same-field controls")

for _ in range(600):
 p=F(r.randrange(0,30),5);n=r.randrange(0,16)
 assert sum(p**i for i in range(n+1))<=(1+p)**n
 # actual finite nilpotent local tensor avoids exp(H²) log fee
 assert sum(p**i/F(__import__('math').factorial(i)) for i in range(n+1))<=(1+p)**n
print("PASS 600 finite local cold auxiliary exponent fee controls")
