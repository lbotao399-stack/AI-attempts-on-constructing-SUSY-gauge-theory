from itertools import product
from collections import defaultdict
from fractions import Fraction as F
import json
N=18;O=(0,0,0);X=(0,0,1);Y=(1,0,1)
def step(x,a,s):
 y=list(x);y[a]=(y[a]+s)%N;return tuple(y)
fix={((0,0,0),1),((1,0,0),1)}
cut={(X,0)}
# Only Cartan e1 first component needed for F23, variable link belongs to axis1 not plane23.
paths=[[(1,1),(2,1),(1,-1),(2,-1)],[(2,1),(1,-1),(2,-1),(1,1)],
 [(1,-1),(2,-1),(1,1),(2,1)],[(2,-1),(1,1),(2,1),(1,-1)]]
def real_f(x):
 acc=F()
 for seq in paths:
  y=x; exp=0
  for a,s in seq:
   if s<0:y=step(y,a,-1)
   exp+=s*((y,a) in fix)
   if s>0:y=step(y,a,1)
  assert y==x
  acc+=F((0,1,0,-1)[exp%4],2)
 return acc
all_local=set()
for (x,a) in fix:
 for yz in product((0,1),(-1,0,1)):all_local.add((x[0],yz[0],yz[1]%N))
f={x:real_f(x) for x in all_local if real_f(x)}
expect={(x,y,z):F(1 if z==1 else -1,2) for x,y,z in product((0,1),(0,1),(1,N-1))}
assert f==expect
st=(X,(0,1,1),(1,1,1),Y)
assert all((x,a) not in fix for x,a in ((X,1),(st[1],0),(Y,1)))
def adj(x,signed):
 for j,sg in product(range(3),(-1,1)):
  y=step(x,j,sg);e=(x,j) if sg==1 else (y,j)
  if e in cut:continue
  yield y, -1 if signed and e in fix else 1
def gv(boundary,signed):
 d=defaultdict(int)
 for x,coeff in boundary.items():
  for y,s in adj(x,signed):
   if y not in (X,Y):d[y]+=s*coeff
 return dict(d)
def Neumann(g,k,signed,depth=21):
 v=g.copy(); a=F()
 for l in range(depth+1):
  a+=sum(F(v.get(x,0))*w for x,w in k.items())/4/8**l
  if l==depth:break
  n=defaultdict(int)
  for x,w in v.items():
   for y,s in adj(x,signed):
    if y not in (X,Y):n[y]+=w*s
  v=dict(n)
 # ||G-G_N|| <= (3/4)^(N+1); use arithmetic-geometric mean ||g|| ||k|| <= mean squares.
 e=F(3,4)**(depth+1)*(sum(w*w for w in g.values())+sum(w*w for w in k.values()))/2
 return a-e,a+e
g=gv({X:1,Y:1},False);k=gv({X:1,Y:-1},True);hvec=gv({X:1},False)
aa=Neumann(g,g,False)
bb=Neumann(k,k,True)
fr={x:w for x,w in f.items() if x not in (X,Y)}
cc=Neumann(hvec,fr,False)
A=(4-aa[1]/8,4-aa[0]/8);B=(4-bb[1]/8,4-bb[0]/8)
H=tuple(f[X]+q/2 for q in cc)
assert F(1,2)<A[0]<=A[1]<B[0]<=B[1] and H[0]>0
D0=(A[0]*B[0]-F(1,4),A[1]*B[1]-F(1,4))
cd=(B[0]-A[1],B[1]-A[0])
# z0 lies near cd/(4 D0); interval for location from x+1/x = 4D0/cd.
# Conservative broad bracket, no floating evidence.
lo=cd[0]/(4*D0[1]);hi=cd[1]/(2*D0[0])
assert 0<lo<hi<1
print(json.dumps(dict(N=N,m=0,verified_actual_magnetic_F23_values=len(f),actual_alternate_path=st,alpha=list(map(float,A)),
 beta=list(map(float,B)),effective_source_h=list(map(float,H)),noncancelled_pole_z_conservative=list(map(float,(lo,hi))),
 normalized_thermal_reverse_moment_claim=False),indent=2))
eta=F(1,12*N**4)
Gerr=eta/(1-eta)  # centered and shifted complement inverse norms <=1 and (1-eta)^-1.
def sqr(g):return sum(x*x for x in g.values())
da=eta+Gerr*sqr(g)/8
db=eta+Gerr*sqr(k)/8
dh=Gerr*(sqr(hvec)+sqr(fr))/4
a,b,h=(A[0]-da,A[1]+da),(B[0]-db,B[1]+db),(H[0]-dh,H[1]+dh)
assert F(1,2)<a[0]<=a[1]<b[0]<=b[1] and h[0]>0
const=(a[0]*b[0]-F(1,4),a[1]*b[1]-F(1,4))
cross=(b[0]-a[1],b[1]-a[0])
lo= cross[0]/(4*const[1])
hi= cross[1]/(2*const[0])
assert F('.0018')<lo<hi<F('.004')
print(json.dumps(dict(all_real_mass_cap=str(eta),actual_pole_lower=float(lo),actual_pole_upper=float(hi),uniform_positive_residue_noncancellation=True),indent=2))
