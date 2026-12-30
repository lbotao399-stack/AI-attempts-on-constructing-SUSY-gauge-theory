from itertools import product,permutations
from functools import cache
def add(a,b):
 c=a.copy()
 for i,x in b.items():c[i]=c.get(i,0)+x
 return {i:x for i,x in c.items() if x}
def scale(a,k):return {i:x*k for i,x in a.items() if x*k}
def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   s=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(i.bit_length()) if i>>k&1)
   out=add(out,{i|j:s*x*y})
 return out
def con(i,a):
 return {j^(1<<i):x*(-1)**((j&((1<<i)-1)).bit_count()) for j,x in a.items() if j>>i&1}
def B(i,j):
 return (1 if i%12<6 else -1)*(-1)**(i%2) if j==i^1 else 0
def gi(i):return {1<<i:1}
@cache
def chi(mask):
 if not mask:return {0:1}
 i=(mask&-mask).bit_length()-1
 e=chi(mask^(1<<i))
 return add(mul(gi(i),e),scale(con(i^1,e),-B(i,i^1)))
def transform(poly):
 out={}
 for m,x in poly.items():out=add(out,scale(chi(m),x))
 return out
def plain(site,u):
 out={}
 for k in range(6):
  i=site*12+2*k
  if (k<3)==u:
   for j in (i,i+1):out=add(out,scale(mul(gi(j),gi(j^1)),-B(j,j^1)))
 return out
def centered(site,u):
 out=plain(site,u);cc=0
 for j in range(site*12,site*12+12):
  if ((j%12)<6)==u:cc+=-B(j,j^1)*B(j,j^1)
 assert cc==-6
 return add(out,{0:cc})
def prod_fields(fs):
 out={0:1}
 for f in fs:out=mul(out,f)
 return out
cases=mut=0
for p in range(4):
 for order in permutations(range(3),p):
  for us in product((False,True),repeat=p):
   actual=prod_fields([centered(s,u) for s,u in zip(order,us)])
   target=prod_fields([plain(s,u) for s,u in zip(order,us)])
   assert transform(actual)==target
   rev={m:x*(-1)**((m.bit_count()*(m.bit_count()-1))//2) for m,x in target.items()}
   assert rev==scale(target,(-1)**p)
   cases+=1
   if p and transform(prod_fields([plain(s,u) for s,u in zip(order,us)]))!=target:mut+=1
for u in (False,True):
 a=transform(prod_fields([centered(0,u),centered(0,u)]))
 t=prod_fields([plain(0,u),plain(0,u)])
 assert a!=t
print('distinct physical 3-color two-chirality centered-word cases',cases,'no-local-contact mutation rejected',mut,'repeated same-site chiral cross-contact mutations rejected',2)
# Noncommutative two-choice ordered expansion tested in actual 2x2 matrices
from random import Random
r=Random(1655)
def mm(a,b):return tuple(sum(a[i*2+k]*b[k*2+j] for k in range(2)) for i in range(2) for j in range(2))
def ma(a,b):return tuple(x+y for x,y in zip(a,b))
def ms(a,w):return tuple(x*w for x in a)
def mp(l):
 v=(1,0,0,1)
 for a in l:v=mm(v,a)
 return v
for t in range(500):
 n=r.randrange(6)
 f=[[tuple(r.randrange(-2,3) for _ in range(4)) for v in range(2)] for j in range(n)]
 w=[[r.randrange(-3,4) for v in range(2)] for j in range(n)]
 left=mp(ma(ms(f[j][0],w[j][0]),ms(f[j][1],w[j][1])) for j in range(n))
 right=(0,0,0,0)
 from math import prod
 for vs in product((0,1),repeat=n):
  right=ma(right,ms(mp(f[j][v] for j,v in enumerate(vs)),prod(w[j][v] for j,v in enumerate(vs))))
 assert left==right
print('500 exact noncommutative ordered two-label Z expansions PASS')
n=12
J=[[((-1)**(i%2) if j==i^1 else 0) for j in range(n)] for i in range(n)]
Pp=[[int(i==j and i<6) for j in range(n)] for i in range(n)]
Pm=[[int(i==j and i>=6) for j in range(n)] for i in range(n)]
def matmul(A,B):return [[sum(a*b for a,b in zip(A[i],c)) for c in zip(*B)] for i in range(n)]
R=matmul(Pp,J)
cases=mutation=0
for i,j in product(range(n),repeat=2):
 assert R[i][j]==((-1)**(i%2) if i<6 and j==i^1 else 0)
 assert Pm[i][j]==int(i>=6 and i==j)
 mutation+=int(R[j][i]!=R[i][j]);cases+=1
assert mutation==6
print('actual raw creation transpose/removal row',cases,'entry checks; mistaken transpose',mutation,'entries rejected')
