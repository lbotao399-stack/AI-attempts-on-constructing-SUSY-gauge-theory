"""Independent exact audit of weighted divergence and quotient test.
Uses Haar polynomial moments on S^3 (SU(2)); no numerical quadrature.
Finite fixtures, not the analytic uniform Wilson Hessian/physical band theorem.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from hashlib import sha1
from pathlib import Path
from random import Random
here=Path(__file__).resolve().parent
pins={
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
 'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
 'soft_strip_quotient131.md':('r131_research','ee6192af574ff36153a6149be9fdf55751875626'),
 'soft_stratified131.md':('r131_research','8bc1b281ea2124c2008916a222205a0f822f16e2')}
def gitsha(b): return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 assert any(p.is_file() and gitsha(p.read_bytes())==pin for p in (here/name,here.parent/folder/name)),name

# Sparse exact rational polynomials in the 8 quaternion coordinates.
def const(a): return {(0,)*8:F(a)} if a else {}
def var(i):
 t=[0]*8;t[i]=1
 return {tuple(t):F(1)}
def add(*ps):
 out={}
 for p in ps:
  for k,v in p.items():out[k]=out.get(k,F(0))+v
 return {k:v for k,v in out.items() if v}
def scale(c,p):return {k:c*v for k,v in p.items() if c*v}
def mul(p,q):
 out={}
 for a,v in p.items():
  for b,w in q.items():
   k=tuple(x+y for x,y in zip(a,b));out[k]=out.get(k,F(0))+v*w
 return {k:v for k,v in out.items() if v}
def power(p,n):
 out=const(1)
 for i in range(n):out=mul(out,p)
 return out
def deriv(p,i):
 out={}
 for k,v in p.items():
  if k[i]:
   j=list(k);j[i]-=1;out[tuple(j)]=v*k[i]
 return out
def qm(a,b):
 # Hamilton product, real polynomial coordinates.
 x,y,z,w=a;s,t,u,v=b
 return (add(mul(x,s),scale(-1,mul(y,t)),scale(-1,mul(z,u)),scale(-1,mul(w,v))),
         add(mul(x,t),mul(y,s),mul(z,v),scale(-1,mul(w,u))),
         add(mul(x,u),scale(-1,mul(y,v)),mul(z,s),mul(w,t)),
         add(mul(x,v),mul(y,u),scale(-1,mul(z,t)),mul(w,s)))
def qi(a):return (a[0],*(scale(-1,b) for b in a[1:]))
Q=[tuple(var(4*g+i) for i in range(4)) for g in (0,1)]
basis=[tuple(const(int(i==j+1)) for i in range(4)) for j in range(3)]
field=[[qm(b,Q[g]) for b in basis] for g in (0,1)]
def X(i,p):
 g,j=divmod(i,3)
 return add(*(mul(field[g][j][k],deriv(p,4*g+k)) for k in range(4)))
def eps(i,j,k):
 if len({i,j,k})<3:return 0
 return 1 if (i,j,k) in ((0,1,2),(1,2,0),(2,0,1)) else -1
def gamma(i,j,k):
 # X_a(q)=a q is right-invariant; bracket is -2 epsilon X.
 gi,a=divmod(i,3);gj,b=divmod(j,3);gk,c=divmod(k,3)
 return -eps(a,b,c) if gi==gj==gk else 0
@lru_cache(None)
def sph_moment(k):
 if any(x%2 for x in k):return F(0)
 n=sum(k)//2;num=1;den=1
 for x in k:
  for j in range(1,x,2):num*=j
 for j in range(n):den*=4+2*j
 return F(num,den)
def integ(p,active,fixed):
 total=F(0)
 for k,v in p.items():
  for g in (0,1):
   a=k[4*g:4*g+4]
   if g in active:v*=sph_moment(a)
   else:
    for c,n in zip(fixed[g],a):v*=c**n
  total+=v
 return total
def qc(vals):return tuple(const(x) for x in vals)
def plaquette(g3,g4):
 return qm(qm(qm(Q[0],Q[1]),qi(qc(g3))),qi(qc(g4)))[0]

# Verify bracket sign on coordinates and unit-sphere Laplacian.
for i,j in product(range(6),repeat=2):
 for x in range(8):
  actual=add(X(i,X(j,var(x))),scale(-1,X(j,X(i,var(x)))))
  expect=add(*(scale(2*gamma(i,j,k),X(k,var(x))) for k in range(6)))
  assert actual==expect
for x in range(8):
 assert add(*(X(i,X(i,var(x))) for i in range(6)))==scale(-3,var(x))

nboch=0
for g3,g4 in [((1,0,0,0),(1,0,0,0)),((0,1,0,0),(0,0,1,0)),
                  ((F(1,2),F(1,2),F(1,2),F(1,2)),(0,0,0,1))]:
 c=plaquette(g3,g4)
 P=add(const(F(4,3)),scale(F(-4,3),power(c,2)))
 # Strictly positive density H^2 on all quaternion configurations.
 H=add(const(2),scale(F(1,2),c),scale(F(1,4),mul(var(0),var(6))))
 for active,fixed in [({0,1},{}),({0},{1:(F(1,2),F(1,2),F(-1,2),F(1,2))}),
                       ({1},{0:(0,0,1,0)})]:
  ids=list(i for i in range(6) if i//3 in active)
  for a,b in [(1,2),(-2,3),(1,1),(0,-1)]:
   V={i:scale((a,b)[i//3],X(i,P)) for i in ids}
   div=add(*(X(i,V[i]) for i in ids))
   VH=add(*(mul(V[i],X(i,H)) for i in ids))
   # H^2(div V + V log H^2)^2=(H div V+2 VH)^2.
   lhs=power(add(mul(H,div),scale(2,VH)),2)
   cov={(i,k):add(X(i,V[k]),*(scale(gamma(i,j,k),V[j]) for j in ids)) for i in ids for k in ids}
   trace=add(*(mul(cov[i,j],cov[j,i]) for i in ids for j in ids))
   ric=scale(2,add(*(power(V[i],2) for i in ids)))
   HessH=add(*(mul(mul(V[i],V[j]),add(X(i,X(j,H)),*(scale(-gamma(i,j,k),X(k,H)) for k in ids))) for i in ids for j in ids))
   rhs=add(mul(power(H,2),add(trace,ric)),scale(-2,mul(H,HessH)),scale(2,power(VH,2)))
   integral_l=integ(lhs,active,fixed)
   integral_r=integ(rhs,active,fixed)
   assert integral_l==integral_r and integral_l>=0
   assert integ(add(mul(power(H,2),div),scale(2,mul(H,VH))),active,fixed)==0
   # Direct weighted integration by parts against nonconstant source h.
   h=add(var(1),mul(var(2),var(7)),scale(F(1,2),c))
   Vh=add(*(mul(V[i],X(i,h)) for i in ids))
   assert integ(add(mul(power(H,2),Vh),mul(h,add(mul(power(H,2),div),scale(2,mul(H,VH))))),active,fixed)==0
   nboch+=1

# Non-Markov reduced observations: preserve response via conditional expectation,
# not differentiation or exact reduced projection propagation.
rng=Random(13206); nquot=0
for _ in range(80):
 # Raw B,C with nonuniform joint law, and deliberately coarse many-to-one labels.
 B=range(5); C=range(4)
 p={(b,c):F(rng.randrange(1,20)) for b in B for c in C}
 Z=sum(p.values()); p={i:v/Z for i,v in p.items()}
 zB=lambda b:b%2; zC=lambda c:c%2
 f={b:F(rng.randrange(-7,8)) for b in B}
 def E(q,event):
  mass=sum(v for i,v in p.items() if event(*i))
  return sum(v*q(*i) for i,v in p.items() if event(*i))/mass
 scores=[]
 for j in range(5):
  raw={i:F(rng.randrange(-6,7)) for i in p}
  mu={c:E(lambda b,d:raw[b,d],lambda b,d:d==c) for c in C}
  scores.append({(b,c):raw[b,c]-mu[c] for b,c in p})
 fh={b:E(lambda a,d:f[a],lambda a,d:zB(a)==zB(b)) for b in B}
 cov=lambda h,s,c:E(lambda b,d:h[b]*s[b,d],lambda b,d:d==c)
 K=max(sum(abs(E(lambda b,d:s[b,d]*t[b,d],lambda b,d:d==c)) for t in scores) for s in scores for c in C)
 loss=E(lambda b,c:(f[b]-E(lambda a,d:f[a],lambda a,d:d==c))**2,lambda b,c:True)
 assert E(lambda b,c:sum(cov(f,s,c)**2 for s in scores),lambda b,c:True)<=K*loss
 error=E(lambda b,c:(f[b]-fh[b])**2,lambda b,c:True)
 for k in (0,1):
  for s in scores:
   sh={(b,c):E(lambda a,d:s[a,d],lambda a,d:zB(a)==zB(b) and zC(d)==zC(c)) for b,c in p}
   obs=lambda b,c:zC(c)==k
   assert E(lambda b,c:fh[b]*s[b,c],obs)==E(lambda b,c:fh[b]*sh[b,c],obs)
   assert E(lambda b,c:sh[b,c],obs)==0
 coarse_error=E(lambda b,c:sum(E(lambda a,d:(f[a]-fh[a])*s[a,d],lambda a,d:zC(d)==zC(c))**2 for s in scores),lambda b,c:True)
 assert coarse_error<=K*error
 nquot+=1
print('PASS',len(pins),'source pins;',36*8,'right-invariant bracket coordinate identities;',nboch,'exact weighted SU(2) Bochner/centering/IBP checks;',nquot,'coarse conditional-score/Jensen mixed-history fixtures')
