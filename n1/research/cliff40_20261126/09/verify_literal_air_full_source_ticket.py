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
A0=[[F(0),F(-1),F(0),F(0)],[F(1),F(0),F(0),F(0)],[F(0),F(0),F(0),F(-1)],[F(0),F(0),F(1),F(0)]]
G0=inv(A0);pf0=pf(A0,list(range(4)))
for _ in range(200):
 A=skew()
 while pf(A,list(range(4)))==0:A=skew()
 pfa=pf(A,list(range(4)));G=inv(A)
 V={};warm={};cold={}
 for i in range(4):
  row={(1<<i)|(1<<(5+r.randrange(4))):F(r.randrange(-3,4),3)}
  # Same original ζ for ordinary linear and cubic.
  if i>=2:
   row=add(row,{(1<<i)|sum(1<<(5+k) for k in r.sample(range(4),3)):F(r.randrange(-3,4),4)})
  V=add(V,row)
  if i%2:warm=add(warm,row)
  else:cold=add(cold,row)
 c={3:F(r.randrange(-3,4),2)}
 mark={(1<<3)|(1<<4)|sum(1<<(5+k) for k in r.sample(range(4),r.choice([0,2,4]))):F(r.randrange(-3,4),3)}
 V=sm([V,c,mark])
 source=exp(V)
 assert source==mul(exp(sm([warm,c,mark])),exp(cold))
 # -1/2 λ^T ΔA λ = -Σ_{i<j} ΔA_ij λ_iλ_j
 delta={(1<<(5+i))|(1<<(5+j)): A0[i][j]-A[i][j] for i in range(4) for j in range(i+1,4)}
 direct=wick(source,G)
 mixed=wick(mul(exp(delta),source),G0)
 assert sc(direct,pfa)==sc(mixed,pf0)
 assert direct==sc(mixed,pf0/pfa)
 assert pf0*wick(exp(delta),G0)[0]==pfa
print("PASS 200 exact physical Pf-once full odd warm/cold mixed same-lambda source/mark contractions")

for _ in range(1300):
 n=r.randrange(1,7);t=F(r.randrange(0,5));cut=[r.randrange(2) for i in range(n)]
 if t:cut=[1]*n
 M=[F(r.randrange(-3,4),4) for i in range(n)]
 assert t*prod(1+x for x in M)==t*prod(1+c*x for c,x in zip(cut,M))
 # exact selected perturbative expansion with no cut in the absent branch
 got=sum(prod(cut[i]*M[i] for i in range(n) if q[i]) for q in product((0,1),repeat=n))
 assert got==prod(1+c*x for c,x in zip(cut,M))
print("PASS 1300 intact-ticket exact selected cut and absent-branch algebra")

# Positive log-word shift amplitude versus constant-one multiplier.
for _ in range(1000):
 d=F(r.randrange(1,5),100);n=r.randrange(1,20)
 a=F(r.randrange(1,50),100)
 fac=(1-d)**(-n)
 assert a*fac<=a*(1+2*d)**n
 # exact marked geometric derivative in one slot, finite partial sum upper
 N=20
 p=sum(F(m+1)*d**m for m in range(N))
 assert p<=(1-d)**(-2)
 # summable weighted word amplitude can be shifted with spare length
 q=F(1,4);w=[q**i for i in range(1,30)]
 amp=sum(w[i-1]*(1-d)**(-i) for i in range(1,30))
 assert amp<=sum(w[i-1]*(1+2*d)**i for i in range(1,30))
print("PASS 1000 raw-word amplitude/length and marked derivative controls")
# Negative: constant-one factors are falsely charged for every unselected word.
assert (1-F(1,20))**(-100)>10
print("PASS 1 negative constant-one overcharge control")
