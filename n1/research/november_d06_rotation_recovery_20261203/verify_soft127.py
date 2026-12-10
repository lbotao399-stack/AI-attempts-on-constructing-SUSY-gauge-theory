"""R127 actual input hashes and geometry, plus exact finite fixtures (not a Wilson simulation)."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from functools import lru_cache
from collections import defaultdict
here=Path(__file__).resolve().parent
for folder,file,sha in [
 ('d06_r78','compressed_gibbs_heatbath.md','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 ('r126_research','soft126.md','ee96f1a57344fd9f103fd4d3412654ec44d89177'),
 ('r126_research','soft_center126.md','9c1f42ff94315a723d67aa61c525a71352a70ed0'),
 ('r126_research','soft_center_review126.md','ef770ac75cd30436987ce7f7ab1c2b38d7b49751')]:
 p=here/file
 if not p.exists():p=here.parent/folder/file
 v=p.read_bytes(); assert sha1(f'blob {len(v)}\0'.encode()+v).hexdigest()==sha
# Noncommuting cyclic physical trace: direct 4-lobe source and positivity of both arcs, including tied levels.
pc=0
for b in range(1,5):
 for N in [24*b+2,32*b+4]:
  D=N//2-1
  a={b+j:1 for j in range(b)}|{2*b+j:-1 for j in range(b)}
  v=a | {D-d:-z for d,z in a.items()}
  assert sum(v.values())==0 and len(v)==4*b
  assert min(min(d+e+1,N-d-e-1) for d in v for e in v)>=2*b+1
  lam=(F(1),F(6,7),F(6,7),F(1,2))
  M=((1,-2,0,3),(-2,0,-1,1),(0,-1,2,3),(3,1,3,4))
  @lru_cache(None)
  def trace(k):
   return sum(lam[i]**(N-k)*lam[j]**k*M[i][j]**2 for i,j in product(range(4),repeat=2))
  direct=sum(x*y*trace(d+e+1) for d,x in v.items() for e,y in v.items())
  price=0
  for i,j in product(range(4),repeat=2):
   if lam[j]>=lam[i]:continue
   q=lam[j]/lam[i]
   A=lambda x: sum(c*x**d for d,c in a.items())
   Ap=lambda x:sum(c*x**d for d,c in v.items())
   assert A(q)>0 and A(1/q)<0 and Ap(q)==A(q)-q**D*A(1/q)>=A(q)
   assert q*Ap(q)**2==q**(N-1)*Ap(1/q)**2
   price+=lam[i]**N*M[i][j]**2*2*q*Ap(q)**2
   pc+=1
  assert price==direct>0
# Genuine time midpoint/reflections for spatial stored links and temporal stored links, incl both whiskers.
gc=0
for N in (42,48,54,64,66):
 for H in (1,2):
  for u in range(H+1,N//8):
   # coordinates in half ticks, modulo 2N. A signed temporal reversal changes orientation and re-stores the edge.
   centers=[(1-N+2*u)%(2*N),(1-2*u)%(2*N)]
   sigma=lambda t,mu: ((1-N//2-t-(mu==0))%N,mu)
   theta=lambda t,mu: ((1-t-(mu==0))%N,mu)
   def collar(a):
    return {(t,mu) for t in range(N) for mu in range(4)
      if min((2*t+(mu==0)-a)%(2*N),(a-2*t-(mu==0))%(2*N))<=2*H}
   l,r=map(collar,centers)
   assert not l&r and {sigma(*v) for v in l}==r
   end=collar(1-N)|collar(1)
   assert {theta(*v) for v in end}==end
   for a in centers:
    c=collar(a); sp={t for t,m in c if m==1}; tm={t for t,m in c if m==0}
    assert len(sp)==2*H and len(tm)==2*H+1
    assert all((t-1)%N in tm and t in tm for t in sp)
   gc+=1
# Exact inhomogeneous folded conditional channels from a finite cyclic local Gibbs law.
# A node (adjoint surrogate a, lift z) with global center flip, positive and reflection invariant.
# Within each two-wall orbit we retain adjoints and only the relative xor. Work by exact transfer sums.
h=lambda x: 1+2*(x//2)
T=[[1+int(i//2==j//2)*3+int((i^j)%2==0)*(1+i//2+j//2)+int(i==j)*3
    for j in range(4)] for i in range(4)]
def matmul(A,B):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
@lru_cache(None)
def Tk(n):
 if n==0:return [[int(i==j) for j in range(4)] for i in range(4)]
 return matmul(Tk(n-1),T)
def joint(N,sites):
 obs=sorted(sites.items())
 if not obs:return sum(Tk(N)[i][i] for i in range(4))
 ans=1
 for i,(a,x) in enumerate(obs):
  b,y=obs[(i+1)%len(obs)]
  ans*=Tk((b-a)%N or N)[x][y]
 return ans
def orbit(x,y):return (x//2,y//2,(x^y)%2)
def probbin(N,A):
 obs={}
 for s,x in A:
  if s in obs and x!=obs[s]:return 0
  obs[s]=x
 return joint(N,obs)
cc=0
for N in [32,36,40]:
 # For this discrete fixture use a site reflection t->-t and half-midpoint sigma:t->-N/2-t.
 N2=N//2; F0={-5:1,-7:-1}; coeff={k%N:c for k,c in F0.items()}|{(-N2-k)%N:-c for k,c in F0.items()}
 g={(-t)%N:c for t,c in coeff.items()}; Z=joint(N,{})
 def score(v,Y):
  W=defaultdict(int); K=defaultdict(int)
  # numerator and unnormalized probability in separate sums
  for val in product(range(4),repeat=2):
   key=orbit(*val);obs=list(zip(Y,val));W[key]+=probbin(N,obs)
   K[key]+=sum(c*h(a)*probbin(N,obs+[(t,a)]) for t,c in v.items() for a in range(4))
  return W,{k:F(K[k],w) for k,w in W.items()}
 layers=[((-N2+j)%N,(-j)%N) for j in range(3,-1,-1)]
 prev=None; model_modulates=False
 for Y in layers:
  W,f=score(coeff,Y)
  e=sum(w*f[k]**2 for k,w in W.items())/Z
  assert e>0
  model_modulates |= any(f[(x,y,0)]!=f[(x,y,1)] for x,y in product(range(2),repeat=2))
  assert all(f[(y,x,z)]==-f[(x,y,z)] for x,y,z in f)
  if prev:
   X,WX,fx,ex=prev; J=defaultdict(int)
   for i,j,k,l in product(range(4),repeat=4):
    J[(orbit(i,j),orbit(k,l))]+=probbin(N,list(zip(X+Y,(i,j,k,l))))
   fine=F(0)
   for a,b in product(range(2),repeat=2):
    sec=[(x,y,w) for (x,y),w in J.items() if x[2]==a and y[2]==b]
    assert sum(w*fx[x] for x,y,w in sec)==0
    for y in set(y for x,y,w in sec):
     cells=[(x,w) for x,z,w in sec if y==z]
     fine+=sum(w*fx[x] for x,w in cells)**2/sum(w for x,w in cells)/Z
    cc+=1
   for y in W:
    assert sum(w*fx[x] for (x,v),w in J.items() if v==y)==W[y]*f[y]
   assert e<=fine<=ex and ex>=e
  prev=(Y,W,f,e)
 assert model_modulates
 wg,fg=score(g,Y)
 direct=F(sum(c*d*h(i)*h(j)*probbin(N,[(t,i),(s,j)])
  for t,c in coeff.items() for s,d in g.items() for i,j in product(range(4),repeat=2)),Z)
 assert fg==f and direct==e
print(f'PASS 4 Wilson pins, {pc} genuine two-arc finite transfer prices incl ties and noncommuting mass, {gc} actual double-collar midpoint/whisker checks, {cc} exact stratified Markov RG fixture sectors (modulating labels; mirrored terminal score).')
