from itertools import product
from fractions import Fraction as F
import json
N=16;T=N//3; eta=F(1,12*N**4)
assert (T-1,T,T+1)==(4,5,6) and T-1>=4 and T+1<=N-4
assert all(k-2>0 and N-k-2>0 for k in (T-1,T,T+1))
o=(F(1),F());r=(F(),F(1));w=(F(3,5),F(4,5))
def m(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def iv(a):return a[0],-a[1]
def p(a,n):
 if n<0:a=iv(a);n=-n
 out=o
 for _ in range(n):out=m(out,a)
 return out
assert p(r,N)==o and p(w,N)[0]!=1
def link(x,d,q):
 if d==1:return m(w,p(q,x[0]%N))
 if d==2:return p(r,x[1]%N)
 return o
def clov(x,a,b,q):
 paths=[[(a,1),(b,1),(a,-1),(b,-1)],[(b,1),(a,-1),(b,-1),(a,1)],
        [(a,-1),(b,-1),(a,1),(b,1)],[(b,-1),(a,1),(b,1),(a,-1)]]
 val=F()
 for seq in paths:
  y=list(x);g=o
  for d,s in seq:
   if s<0:y[d]-=1
   u=link(y,d,q);g=m(g,u if s>0 else iv(u))
   if s>0:y[d]+=1
  assert list(x)==y
  val+=g[1]/2
 return val
for tt,x1,s,dd,ee in product(range(N),(0,1,2,3,15),(1,-1),range(4),range(4)):
 if dd<ee: assert clov((tt,x1,0,0),dd,ee,r if s>0 else iv(r))=={(0,1):F(2*s),(1,2):F(2)}.get((dd,ee),0)
def gp(*xs):
 r=0;sg=1
 for x in xs:
  sg*=(-1)**sum(1 for i in range(4) for j in range(i) if (r>>i)&(x>>j)&1)
  r^=x
 return r,sg
def ee_b(t,b,sink,probe,sg):
 Y=((0,(b**(N-1-t)-b**(t-1))/(2*(1+b**N))),(1,(b**(N-1-t)+b**(t-1))/(2*(1+b**N))))
 fam={'E':[(3,F(2*sg))],'B':[(6,F(2))]}
 fam['X']=fam['E']+fam['B']
 out=[]
 for h in (0,1):
  x=F()
  for (a,z),(v,y),(c,w) in product(fam[sink],Y,fam[probe]):
   q,sgn=gp(h,a,v,c)
   if not q:x-=4*sgn*z*y*w
  out.append(x)
 return out
def values(mass,sg):
 b=1+mass
 CX=ee_b(T,b,'X','X',sg)
 sl={}
 for k,l in product(('E','B'),repeat=2):
  sl[k+l]=[(x-y)/2 for x,y in zip(ee_b(T+1,b,k,l,sg),ee_b(T-1,b,k,l,sg))]
 assert CX[1]==0 and sl['EB']==sl['BE']==[0,0]
 assert sl['EE'][1]==-sl['BB'][1]
 D=CX[0]*sl['EE'][0]-CX[1]*sl['EE'][1]
 if mass<0:
  assert CX[0]<0 and sl['EE'][1]>0>sl['BB'][1] and sl['EE'][0]>0>D
 else: assert D==0 and all(y==0 for x in sl.values() for y in x)
 return dict(cfull=list(map(float,CX)),D_proxy=float(D),native_l2_slopes={k:float(x[1]) for k,x in sl.items()})
rows={}
for mass in (-F(1,5184),-eta/2,F()):
 v=values(mass,1);w2=values(mass,-1)
 assert v==w2
 rows[str(mass)]=v
print(json.dumps(dict(N=N,native_center=T,strictly_separated_stencil=[4,5,6],
 actual_marked_field=True,actual_conditioned_toron_law=True,true_full_physical_law=False,
 opposite_sign_definiteness_not_transfer_PSD=True,rows=rows),indent=2))
