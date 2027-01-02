"""Exact periodic cochain test of signed-centered incidence incl wrap."""
from itertools import product
from random import Random
r=Random(20270102)
checks=wind=neg=0
for n in (2,3,4,5,6):
  dim=4
  sites=list(product(range(n),repeat=dim))
  def step(x,j,s):
    y=list(x);y[j]=(y[j]+s)%n;return tuple(y)
  def disp(root,x,j):
    u=(x[j]-root[j])%n
    return u if 2*u<=n else u-n
  def run(j,d):return [(j,1 if d>=0 else -1)]*abs(d)
  def route(root,x):return sum([run(j,disp(root,x,j)) for j in range(dim)],[])
  def path(a,x,p):
    z=0
    for j,s in p:
      y=step(x,j,s);z+=s*a[x if s==1 else y,j];x=y
    return z,x
  def curl(a,x,i,j):
    return a[x,i]+a[step(x,i,1),j]-a[step(x,j,1),i]-a[x,j]
  for _ in range(15):
    a={(x,j):r.randrange(-8,9) for x in sites for j in range(dim)}
    root=r.choice(sites)
    for _ in range(30):
      x=r.choice(sites);j=r.randrange(dim);e=(x,j)
      before=sum([run(i,disp(root,x,i)) for i in range(j)],[])
      d=disp(root,x,j);pre=before+run(j,d)
      tail=sum([run(i,disp(root,x,i)) for i in range(j+1,dim)],[])
      P,Q=path(a,root,pre+tail)
      assert Q==x
      _,h=path(a,root,pre)
      hits=0
      for i,s in tail:
        lower=h if s==1 else step(h,i,-1)
        hits-=s*curl(a,lower,j,i)
        h=step(h,i,s)
      y=step(x,j,1)
      W=path(a,path(a,root,before)[1],[(j,1)]*n)[0] if d==n//2 else 0
      wind+=d==n//2;neg+=d<0
      assert path(a,root,pre+[(j,1)]+tail)[0]-path(a,root,route(root,y))[0]==W
      assert a[e]-(path(a,root,route(root,y))[0]-P)==hits+W
      checks+=1
print("PASS",checks,"periodic stored-link identities,",wind,"actual centered wraps,",neg,"inverse-run cases")
