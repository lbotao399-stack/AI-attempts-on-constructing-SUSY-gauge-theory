from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(315)
n=24
Z=(F(0),)*3; ONE=(F(1),*Z)
def shift(x,i,a=1):return tuple((v+a*(k==i))%n for k,v in enumerate(x))
def distance(x,y):return max(min((a-b)%n,(b-a)%n) for a,b in zip(x,y))
def verts(x,i,j):return {x,shift(x,i),shift(x,j),shift(shift(x,i),j)}
def face(x,i,j):return [(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]
def roots(y):return tuple((2*a+1)%n for a in y)
def children(x,i):return [(x,i),(shift(x,i),i)]
def boundary(x,i,j):
  return children(x,i)+children(shift(x,i,2),j)+children(shift(x,j,2),i)+children(x,j)
def groups(D,R):
  p={x:x for x in D}
  def find(x):
    while p[x]!=x:x=p[x]
    return x
  for x in D:
   for y in D:
    if distance(x,y)<=2*R:p[find(x)]=find(y)
  return {x:find(x) for x in D}
def witness(e,D):
  x,i=e
  return {d for d in D if min(distance(d,x),distance(d,shift(x,i)))<=1}
def own(e,D,G):
  w=witness(e,D);o={G[d] for d in w}
  assert len(o)<=1
  return next(iter(o),None)
def qmul(a,b):
  u=a[1:];v=b[1:]
  return (a[0]*b[0]-sum(x*y for x,y in zip(u,v)),*(a[0]*v[i]+b[0]*u[i]-u[(i+1)%3]*v[(i+2)%3]+u[(i+2)%3]*v[(i+1)%3] for i in range(3)))
def prodq(*args):
  a=ONE
  for b in args:a=qmul(a,b)
  return a
def cq(a):return (a[0],*(-v for v in a[1:]))
def ad(a,b):return prodq(a,b,cq(a))
def qu():
  a=F(3,5);v=[F(0)]*3;v[r.randrange(3)]=r.choice([-1,1])*F(4,5)
  return (a,*v)
# A literal physical boundary/child roster and exact 4-face
# ordered shelling. Unit quaternions are a diagnostic only.
cnt=0
for _ in range(160):
 x=roots(tuple(r.randrange(n//2) for _ in range(4)));i,j=r.sample(range(4),2)
 xx=shift(x,i);yy=shift(x,j);xy=shift(xx,j)
 E={e for u,v in [(x,i),(xx,i),(yy,i),(xy,i)] for e in face(u,v,j)}
 U={e:qu() for e in E}
 def P(a):b,c,d,e=face(a,i,j);return prodq(U[b],U[c],cq(U[d]),cq(U[e]))
 lo=prodq(ad(U[(x,i)],P(xx)),P(x))
 hi=prodq(ad(U[(yy,i)],P(xy)),P(yy))
 shell=prodq(lo,ad(U[(x,j)],hi))
 a,b,c,d,e,f,g,h=boundary(x,i,j)
 direct=prodq(U[a],U[b],U[c],U[d],cq(U[f]),cq(U[e]),cq(U[h]),cq(U[g]))
 assert shell==direct;cnt+=1
# Actual fine bad vertex groups, originally fixed enlarged
# local radius R includes changed windows plus hard descendants.
D=set()
for x,i,j in [((0,0,0,0),0,1),((12,12,12,12),0,1),((23,0,0,0),0,2)]:
 D|=verts(x,i,j)
G=groups(D,3);assert len(set(G.values()))==2
samples=[tuple(r.randrange(n) for _ in range(4)) for _ in range(500)]
samples.extend(D)
for x in samples:
 i,j=r.sample(range(4),2)
 fs=face(x,i,j);os={own(e,D,G) for e in fs}-{None};assert len(os)<=1
 coarse=roots(tuple(a//2 for a in x));es=boundary(coarse,i,j)
 os={own(e,D,G) for e in es}-{None};assert len(os)<=1
 # Every changed 2-child read belongs to one group.
 os={own(e,D,G) for e in children(coarse,i)}-{None};assert len(os)<=1
 cnt+=3
# Finite decorated component factorization and mandatory
# assignment identity at actual original flag group ids.
owners=list(set(G.values()));assert len(owners)==2
mats=[F(2,3),F(3,5)]
for _ in range(40):
 opt=[({owners[r.randrange(2)]},F(r.randrange(-4,5),11)) for _ in range(4)]
 if r.randrange(2):opt.append((set(owners),F(1,13)))
 full=__import__('math').prod(mats)*__import__('math').prod(1+v for _,v in opt)
 accum=0
 for chosen in product([0,1],repeat=len(opt)):
  connect=any(c and len(s)==2 for c,(s,v) in zip(chosen,opt))
  cc=[set(owners)] if connect else [{o} for o in owners]
  val=F(1);allflags=set()
  for C in cc:
   J={x for x in D if G[x] in C};assert J and not allflags.intersection(J);allflags|=J
   w=__import__('math').prod(mats[i] for i,o in enumerate(owners) if o in C)
   for c,(s,v) in zip(chosen,opt):
    if c and s<=C:w*=v
   val*=w
  assert allflags==D
  accum+=val;cnt+=1
 assert accum==full
# Native old index support predicate radius exact.
assert F(1,250)+F(1,12000)==F(49,12000)<F(1,240)
assert 240*F(1,12000)==F(1,50)
assert 1-(240*F(49,12000))**2==F(99,2500)
print("PASS",cnt,"exact physical hard2 shell/flag owner and decorated packing checks")
