from cube import *
from collections import Counter
from itertools import combinations
n=17
counts=Counter(); faces=Counter()
for a in product(range(N),repeat=3):
 for k in range(3):
  nodes=[a]
  for _ in range(1,n):nodes.append(shift(nodes[-1],k))
  r=set(q for m in nodes for q in cube(m))
  f=set((b if side==0 else shift(b,t),i,j)
   for b in nodes for i,j in combinations(range(3),2)
   for t in range(3) if t not in (i,j) for side in range(2))
  assert len(f)==5*n+1 and len(r)==8*n+4
  counts.update(r);faces.update(f)
assert len(counts)==len(faces)==3*N**3
assert set(counts.values())=={8*n+4} and set(faces.values())=={5*n+1}
def expu(x,J=120):
 h=F(1);s=h
 for j in range(1,J+1):h*=x/j;s+=h
 h*=x/(J+1)
 return s+h/(1-x/(J+2))
def certstrip(n,s):
 links=8*n+4; face=5*n+1; scale=F(links,2*face)
 z,r=series(s,scale)
 zz,rr=series(s,scale*2)
 c=raw(z,[1]); L=9
 U=[]
 for l, q in enumerate(char(2*L+1)):
  if l==0:U.append(F(1));continue
  u=(abs(raw(z,q))+r*(l+1))/((l+1)*(c-r))
  U.append(F((u*10**24).__ceil__(),10**24))
 M=(raw(zz,[1])+rr)/(c-r)**2
 M=F((M*10**14).__ceil__(),10**14)
 def dot(M,v):return [sum(a*b for a,b in zip(row,v)) for row in M]
 head=[[U[i]**2*U[j]**2*sum((d+1)*U[d] for d in range(abs(i-j),i+j+1,2)) for j in range(L+1)] for i in range(L+1)]
 # Positive magnitude head upper norm: iterate positive vector for Collatz row bounds.
 v=[F(1)]*(L+1)
 for _ in range(6):
  y=dot(head,v)
  v=[max(F(1,10**15), F((a/y[0]*10**15).__ceil__(),10**15)) for a in y]
 H=max(a/b for a,b in zip(dot(head,v),v))
 # T=D M_w D, D=diag(a_l²), ||M_w||≤wmax/c0 and ||Dtail||≤M/(L+2)².
 maxaction=(s+4/s)*2*scale
 W=expu(maxaction)/(c-r)
 dt=M/(L+2)**2
 # Resolve a sharper spectral norm by a 2x2 block test.
 # Cross bound W dt; tail block W dt². For T positive use bound λ≤H+cross²/(H-tail).
 tt=W*dt**2
 ct=W*dt
 assert H>tt
 Rho=H+ct**2/(H-tt)
 vertex=sum((l+1)**2*U[l]**6 for l in range(L+1))+M**3/(3*(L+1)**3)
 b=(face*ln(c+r)[1]+ln(vertex)[1]+(n-1)*ln(Rho)[1])/links
 return b,Rho,vertex
s=F(25,16)
p17,rho,m=certstrip(n,s)
chi=(newp8+Clo-p17)/s
B=(12+F(3,1259712))*(3-chi)/4
print(json.dumps(dict(strip=n,edges=8*n+4,faces=5*n+1,pressure_bound=float(p17),true_chi2_lower=float(chi),B_upper=float(B),normalized_transfer_norm_upper=float(rho),end_vector_sq_upper=float(m)),indent=2))
assert p17<F('3.284345877') and chi>F('.8026724304') and B<F('6.591984018')
