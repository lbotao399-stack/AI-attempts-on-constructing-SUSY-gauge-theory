from fractions import Fraction as F
from itertools import product,permutations,combinations
import random
rng=random.Random(20270102)
def mul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(p):return (p[0],-p[1],-p[2],-p[3])
def prodq(*ps):
 ans=(F(1),F(0),F(0),F(0))
 for p in ps:ans=mul(ans,p)
 return ans
basis=[(F(1),0,0,0),(0,F(1),0,0),(0,0,F(1),0),(0,0,0,F(1)),(F(3,5),F(4,5),0,0),(F(5,13),0,F(12,13),0)]
def step(x,i,a,n):
 y=list(x);y[i]=(y[i]+a)%n;return tuple(y)
def action(x,perm,sg,center,n):
 out=[0]*4
 for i,j in enumerate(perm):out[j]=(center[j]+sg[i]*(x[i]-center[i]))%n
 return tuple(out)
def actioninv(y,perm,sg,center,n):
 return tuple((center[i]+sg[i]*(y[perm[i]]-center[perm[i]]))%n for i in range(4))
def signededge(x,i,perm,sg,center,n):
 z=action(x,perm,sg,center,n)
 return (z if sg[i]==1 else step(z,perm[i],-1,n),perm[i])
def face(x,ij,perm,sg,center,n):
 y=action(x,perm,sg,center,n)
 for i in ij:
  if sg[i]==-1:y=step(y,perm[i],-1,n)
 return y,tuple(sorted(perm[i] for i in ij))
def faceinv(y,ij,perm,sg,center,n):
 orig=tuple(sorted(perm.index(j) for j in ij));x=y
 for i in orig:
  if sg[i]==-1:x=step(x,perm[i],1,n)
 return actioninv(x,perm,sg,center,n),orig
def plaq(V,x,i,j,n):
 return prodq(V(x,i),V(step(x,i,1,n),j),inv(V(step(x,j,1,n),i)),inv(V(x,j)))
count=0
for n in [4,6]:
 U={(x,i):rng.choice(basis) for x in product(range(n),repeat=4) for i in range(4)}
 V=lambda x,i:U[x,i]
 for perm in permutations(range(4)):
  for sg in product([-1,1],repeat=4):
   center=tuple(2*rng.randrange(n//2)+1 for i in range(4))
   for _ in range(4):
    x=tuple(rng.randrange(n) for i in range(4))
    def Vs(x,i):
     z,j=signededge(x,i,perm,sg,center,n)
     u=V(z,j)
     return u if sg[i]==1 else inv(u)
    for i,j in combinations(range(4),2):
     y,I=face(x,(i,j),perm,sg,center,n)
     assert faceinv(y,I,perm,sg,center,n)==(x,(i,j))
     assert action(x,perm,sg,center,n) in {y,step(y,I[0],1,n),step(y,I[1],1,n),step(step(y,I[0],1,n),I[1],1,n)}
     assert plaq(Vs,x,i,j,n)[0]==plaq(V,y,*I,n)[0]
     count+=1
    for i in range(4):
     y,j=signededge(x,i,perm,sg,center,n)
     assert action(x,perm,sg,center,n) in {y,step(y,j,1,n)}
     v,q=rng.choice(basis),rng.choice(basis)
     a=mul(v,inv(q))
     b=mul(inv(v),q) if sg[i]==-1 else a
     assert a[0]==b[0];count+=1
print('PASS:',count,'exact signed face permutations, quaternion chord and noise incident checks')
