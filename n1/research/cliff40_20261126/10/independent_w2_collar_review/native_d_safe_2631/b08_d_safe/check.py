from fractions import Fraction as F
from itertools import product
import json
N=36; eta=F(1,12*N**4); one=(F(1),F(0)); r=(F(0),F(1))
q1=(F(3,5),F(4,5)); q3=(F(4,5),F(3,5))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def inv(a):return a[0],-a[1]
def link(x,i):
 if i in (1,3) and x[0]%N in (1,12,13):return q1 if i==1 else q3
 if i==2:return (one,r,(-F(1),F()),inv(r))[x[1]%4]
 return one
def clov(t,i,j,x1):
 pats=[[(i,1),(j,1),(i,-1),(j,-1)],[(j,1),(i,-1),(j,-1),(i,1)],
       [(i,-1),(j,-1),(i,1),(j,1)],[(j,-1),(i,1),(j,1),(i,-1)]]
 v=F()
 for seq in pats:
  x=[t,x1,0,0]; g=one
  for a,s in seq:
   if s<0:x[a]-=1
   u=link(x,a); g=mul(g,u if s>0 else inv(u))
   if s>0:x[a]+=1
  assert x==[t,x1,0,0]
  v+=g[1]/2
 return v
for t,x,i,j in product((0,11,12,13),(0,1,2,3,35),range(4),range(4)):
 if i>=j:continue
 sg=-1 if t==13 else 1
 exp={(0,1):sg*F(4,5),(0,3):sg*F(3,5),(1,2):F(2)}.get((i,j),F())
 assert clov(t,i,j,x)==exp
def gm(a,b):
 return (a^b,(-1)**sum(1 for i in range(4) for j in range(i) if (a>>i)&(b>>j)&1))
def mark(b,t,kind):
 y0=(b**(35-t)-b**(t-1))/(2*(1+b**36)); y1=(b**(35-t)+b**(t-1))/(2*(1+b**36))
 M=F(2);sg=-1 if t==13 else 1; e=sg*F(4,5); f=sg*F(3,5)
 sink={'c':[(3,e),(9,f),(6,M)],'tau':[(2,e),(8,f)],'s':[(2,-e),(8,-f),(7,M)]}[kind]
 out=[]
 for p in (0,1):
  x=F()
  for (aa,a),(bb,y),(cc,c) in product(sink,((0,y0),(1,y1)),((3,F(4,5)),(9,F(3,5)),(6,M))):
   ab,s=gm(p,aa);ab,t1=gm(ab,bb);ab,t2=gm(ab,cc)
   if ab==0:x-=4*s*t1*t2*a*y*c
  out.append(x)
 return out
rows={}
for m in (-eta,F(),eta):
 b=1+m
 c1,c2=mark(b,12,'c')
 t1,t2=[(w-u)/2 for w,u in zip(mark(b,13,'tau'),mark(b,11,'tau'))]
 s1,s2=[(w-u)/2 for w,u in zip(mark(b,13,'s'),mark(b,11,'s'))]
 D=c1*t2-c2*t1; P=s2*t1-s1*t2
 assert P==8*b**20*(1-b**4)*(1+b**24)/(1+b**36)**2
 assert D<-F(23,2)
 if not m: assert D==-12 and P==0 and (c1,c2,t1,t2,s1,s2)==(0,6,2,0,-2,0)
 rows[str(m)]=dict(D=float(D),P=float(P),marks=list(map(float,[c1,c2,t1,t2,s1,s2])))
print(json.dumps(dict(native_two_electric_planes=["01","03"],static_magnetic_plane="12",zero_monopole_cube_charge=True,
 conditional_cartan_uniform_in_remote_links=True,ambient_claim=False,rows=rows),indent=2))
