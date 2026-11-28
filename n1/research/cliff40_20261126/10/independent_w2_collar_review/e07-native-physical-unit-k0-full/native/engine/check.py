from fractions import Fraction as F
from math import comb,factorial
from itertools import product
X=[F(i,4) for i in [-3,-2,-1,1,2,3]]
Y=[F(i,4) for i in [-3,-1,0,1,3]]
U=[F(i,8) for i in [0,-1,1,-2,2]]
E=[(i,j,k) for k in range(5) for i in range(6-k) for j in range(5-k)]
pts=[(X[i],Y[j],U[k]) for i,j,k in E]
assert all(u*u <= (1-x*x)*(1-y*y) for x,y,u in pts)
zero=[F(0)]*len(E)
def add(A,B,c=1):
 for j,x in enumerate(B): A[j]+=c*x
def poly(a,k):
 p=[F(1)]
 for t in a[:k]:
  q=[F(0)]*(len(p)+1)
  for i,c in enumerate(p): q[i+1]+=c;q[i]-=t*c
  p=q
 return p
N=[tuple(poly(a,k) for a,k in zip((X,Y,U),e)) for e in E]
def evalp(p,x): return sum(c*x**i for i,c in enumerate(p))
def nev(N,p):
 z=F(1)
 for f,x in zip(N,p): z*=evalp(f,x)
 return z
A=[]
for l,p in enumerate(pts):
 a=zero.copy();a[l]=1
 for j in range(l): add(a,A[j],-nev(N[j],p))
 d=nev(N[l],p);assert d and all(not nev(q,p) for q in N[l+1:])
 A.append([x/d for x in a])
B=[zero.copy() for _ in E];ii={e:i for i,e in enumerate(E)}
for k,(p,q,r) in enumerate(N):
 for i,j,h in product(range(len(p)),range(len(q)),range(len(r))):
  c=p[i]*q[j]*r[h]
  if c:add(B[ii[i,j,h]],A[k],c)
for i,p in enumerate(pts):
 for j in range(70):
  assert sum(p[0]**a*p[1]**b*p[2]**c*B[k][j] for k,(a,b,c) in enumerate(E))==(i==j)
C=sum(3**k*sum(map(abs,row)) for (_,_,k),row in zip(E,B))
def exact_bound(raw,rad):
 ctr=[sum(a*b for a,b in zip(x,raw)) for x in B]
 rr=[rad*sum(map(abs,x)) for x in B]
 return sum(3**k*(abs(a)+r) for (_,_,k),a,r in zip(E,ctr,rr))
# Weighted moments with circular Haar marginal. Safe fixed-point brackets.
S=1<<112
def ceiling(x):return -((-x.numerator)//x.denominator)
def rounddown(x):return F(x.numerator*S//x.denominator,S)
def roundup(x):return F(ceiling(x*S),S)
class I:
 def __init__(self,l,h=None):
  self.l=rounddown(F(l));self.h=roundup(F(l if h is None else h))
 def __add__(a,b):return I(a.l+b.l,a.h+b.h)
 def __mul__(a,b):
  r=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I(min(r),max(r))
 def div(a,b):
  assert b.l>0
  return a*I(1/b.h,1/b.l)
def haar(n):
 return F(0) if n%2 else F(comb(n,n//2), (n//2+1)*4**(n//2))
def tilt(t,n):
 v=sum(F(t**j,factorial(j))*haar(n+j) for j in range(160))
 er=F(t**160,factorial(160))/(1-F(t,161))
 return I(v,v+er)
def iv(n):
 v=sum(F(4**(2*j+n),factorial(j)*factorial(j+n)) for j in range(72))
 er=F(4**(144+n),factorial(72)*factorial(72+n))/(1-F(16,73*(73+n)))
 return I(v,v+er)
def cheb(n,j):return (-1)**j *2**(n-2*j)*comb(n-j,j)
def moments(t):
 a=[tilt(t,k) for k in range(20)]
 return {(k,j):sum((a[k+2*s]*I((-1)**s*comb(j,s)) for s in range(j+1)),I(0)).div(a[0])
         for k in range(18) for j in range((19-k)//2+1)}
def physical_weights():
 XX,YY=moments(24),moments(40)
 K=[I(0) for k in range(13)]
 for n in range(13):
  for j in range(n//2+1):
   K[n-2*j]=K[n-2*j]+iv(n+1)*I(F((n+1)*cheb(n,j),4))
 R=[]
 for a,b,k in E:
  r=I(0)
  for d in range(13):
   for j in range(d+1):
    if (j+k)%2:continue
    v=(j+k)//2
    r=r+I(F(comb(d,j),2*v+1))*K[d]*XX[a+d-j,v]*YY[b+d-j,v]
  R.append(r)
 return [sum((w*I(row[j]) for w,row in zip(R,B)),I(0)) for j in range(70)]
if __name__=='__main__':
 import runpy,sys,io,contextlib
 from pathlib import Path
 from hashlib import sha256
 args=sys.argv[1:];base=Path(args[0]);native=args[1]
 assert sha256(base.read_bytes()).hexdigest()==sys.argv[3]
 sys.argv=[str(base),native]
 with contextlib.redirect_stdout(io.StringIO()):d=runpy.run_path(base)
 vals=[F(float(d['randless'](float(x),float(y),float(u)/float((1-x*x)*(1-y*y))**.5)[1])) for x,y,u in pts]
 rho=F(1,10**13)
 if len(args)==4:
  import json
  cert=json.loads(Path(args[3]).read_text())
  assert cert['format']=='native-marked-node-interval-v1'
  assert cert['reference_source_sha256']==args[2]
  assert cert['points']==[[str(z) for z in p] for p in pts]
  assert len(cert['intervals'])==70
  boxes=[(F(a),F(b)) for a,b in cert['intervals']]
  assert all(a<=b for a,b in boxes)
  vals=[(a+b)/2 for a,b in boxes];rho=max((b-a)/2 for a,b in boxes)
 L=exact_bound(vals,rho)
 W=physical_weights()
 bb=sum((a*I(v-rho,v+rho) for a,v in zip(W,vals)),I(0))
 norm=sum(max(abs(a.l),abs(a.h)) for a in W)
 print('nodes',len(vals),'exact gain',float(C),'direct integral gain',float(norm),'weighted L (conditional)',float(L))
 print('conditional N12',float(bb.l),float(bb.h),'conditional full lower',float(bb.l-F(3,100)*L))
 print('outward transport from supplied intervals only' if len(args)==4 else 'status CONDITIONAL_NODE_RADIUS_ONLY')
 print('radius for positive lower around these centers',float((sum((a*I(v) for a,v in zip(W,vals)),I(0)).l-F(3,100)*exact_bound(vals,F(0)))/(norm+F(3,100)*C)))
