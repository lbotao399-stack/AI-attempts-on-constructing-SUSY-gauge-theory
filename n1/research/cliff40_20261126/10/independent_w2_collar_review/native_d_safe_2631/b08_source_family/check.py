from fractions import Fraction as F
from itertools import product
import json
N=36; Vs=N**3; eta=F(1,12*N**4)
o=(F(1),F(0)); r=(F(0),F(1)); q=(F(4,5),F(3,5))
def mul(a,b): return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def inv(a): return a[0],-a[1]
def p(a,n):
 z=o
 for _ in range(n): z=mul(z,a)
 return z
ordA=[35,0,1]; ordB=list(range(9,16))
es={t:p(q,j) for q0 in (ordA,ordB) for j,t in enumerate(q0)}
toron=(F(12,13),F(5,13))
# Allow one actual nontrivial spatial U1 toron, independently inside the second interval.
tor={t:toron for t in ordB}
def link(x,j):
 if j==1:return mul(es.get(x[0]%N,o),tor.get(x[0]%N,o))
 if j==2:return p(r,x[1]%4)
 return o
def clov(t,a,b,x1):
 leaves=[[(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],
         [(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]
 z=F()
 for seq in leaves:
  x=[t,x1,0,0]; g=o
  for j,s in seq:
   if s<0:x[j]-=1
   u=link(x,j); g=mul(g,u if s>0 else inv(u))
   if s>0:x[j]+=1
  assert x==[t,x1,0,0]
  z+=g[1]/2
 return z
for t,x1,a,b in product((0,10,11,12,13,14),(0,1,2,3,35),range(4),range(4)):
 if a>=b:continue
 c=F(6,5) if (a,b)==(0,1) else F(2) if (a,b)==(1,2) else F()
 assert clov(t,a,b,x1)==c,(t,x1,a,b,clov(t,a,b,x1),c)
assert p(toron,N)[0]!=1
def gm(a,b):
 return (a^b,(-1)**sum(1 for i in range(4) for j in range(i) if (a>>i)&(b>>j)&1))
def ward(t,b,kind):
 A=(b**(35-t)-b**(t-1))/(2*(1+b**N))
 B=(b**(35-t)+b**(t-1))/(2*(1+b**N))
 E=F(6,5);M=F(2)
 sink={'c':((3,E),(6,M)),'tau':((2,E),),'s':((2,-E),(7,M))}[kind]
 pr=((3,E),(6,M)); out=[]
 for proj in (0,1):
  acc=F()
  for (a,x),(z,y),(c,k) in product(sink,((0,A),(1,B)),pr):
   d,s=gm(proj,a);d,s2=gm(d,z);d,s3=gm(d,c)
   if d==0: acc-=4*s*s2*s3*x*y*k
  out.append(acc)
 return out
records={}
for m in (-eta,F(),eta):
 b=1+m
 c1,c2=ward(12,b,'c')
 t1,t2=[(w-u)/2 for w,u in zip(ward(13,b,'tau'),ward(11,b,'tau'))]
 s1,s2=[(w-u)/2 for w,u in zip(ward(13,b,'s'),ward(11,b,'s'))]
 D=c1*t2-c2*t1; P=s2*t1-s1*t2
 if not m:assert D==P==0 and c1==0 and c2==F(128,25)
 else: assert D and P
 records[str(m)]=dict(chiE="6/5",marks=list(map(float,[c1,c2,t1,t2,s1,s2])),D=float(D),P=float(P))
t0=set()
for x,y,z in product(range(0,N,2),range(0,N,2),range(N)):
 tile={(x,y,z,0),(x+1,y,z,1),(x,y+1,z,0),(x,y,z,1)}
 assert not(t0 & tile)
 t0.update(tile)
assert len(t0)==Vs
print(json.dumps(dict(real_source_times=[0,10,11,12,13,14],finite_native_slope_records=records,
 fixed_trace_spatial_pairs_disjoint=10*Vs//4,cartan_subgroup_parameter_dim_upper=2*(Vs+3),
 saturated_codim_lower=90*Vs-(3*Vs+2*(Vs+3)),ambient_claim=False),indent=2))
