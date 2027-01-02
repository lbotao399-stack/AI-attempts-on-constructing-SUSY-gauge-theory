from fractions import Fraction as F
from itertools import permutations,product
from collections import Counter,defaultdict
from math import factorial
from random import Random
r=Random(149)
checks=0
# Each genuine coefficient of repeated path/color atoms occurs
# with weight product multiplicities! / degree!.
for d in [3,4]:
  for _ in range(100):
    m=tuple((r.randrange(4),r.randrange(3)) for _ in range(d));c=F(r.randrange(-9,10),7)
    tuples=set(permutations(m));mult=Counter(m)
    w=c*F(__import__('math').prod(factorial(v) for v in mult.values()),factorial(d))
    assert sum(w for _ in tuples)==c
    vals={(g,k):F(r.randrange(-5,6),3) for g in range(4) for k in range(3)}
    def eval_(seq):return __import__('math').prod(vals[a] for a in seq)
    assert sum(w*eval_(a) for a in tuples)==c*eval_(m)
    checks+=2
Z=(F(0),)*3; Q0=(F(0),)*4; Q1=(F(1),*Z)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def smul(c,a):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def br(a,b):return smul(-2,cross(a,b))
def det(a,b,c):return dot(a,cross(b,c))
def qmul(a,b):return (a[0]*b[0]-dot(a[1:],b[1:]),*add(add(smul(a[0],b[1:]),smul(b[0],a[1:])),smul(-1,cross(a[1:],b[1:]))))
def qc(a):return (a[0],*smul(-1,a[1:]))
def pmul(a,b):return [tuple(sum(qmul(a[j],b[i-j])[k] for j in range(i+1)) for k in range(4)) for i in range(3)]
def pc(a):return list(map(qc,a))
def exp(a):return [Q1,(F(0),*a),(-dot(a,a)/2,*Z)]
n=3
sites=list(product(range(n),repeat=4))
A={(x,i):tuple(F(r.randrange(-4,5),3) for _ in range(3)) for x in sites for i in range(4)}
def shift(x,i,s):return tuple((v+s*(j==i))%n for j,v in enumerate(x))
def path(x,pp):
  p=[Q1,Q0,Q0]
  for i,s in pp:
    y=shift(x,i,s)
    p=pmul(p,exp(A[(x,i)] if s==1 else smul(-1,A[(y,i)])))
    x=y
  return x,p
def rev(pp):return [(i,-s) for i,s in pp[::-1]]
def canonical(pp):
  return [(i,1 if z>0 else -1) for i in range(4) for z in [sum(s for j,s in pp if j==i)] for _ in range(abs(z))]
def face(x,i,j):return path(x,[(i,1),(j,1),(i,-1),(j,-1)])[1]
def based(x,p,ij):
  y,T=path(x,p);P=face(y,*ij)
  return pmul(pmul(T,P),pc(T))
def deg34(bs):
  a,b,c=(B[1][1:] for B in bs);x,y,z=(B[2][1:] for B in bs)
  return det(a,b,c),det(x,b,c)+det(a,y,c)+det(a,b,z)
for _ in range(75):
  x=r.choice(sites);ps=[[(r.randrange(4),r.choice([-1,1])) for _ in range(r.randrange(1,6))] for j in range(3)]
  ijs=[tuple(sorted(r.sample(range(4),2))) for j in range(3)]
  Bs=[based(x,p,ij) for p,ij in zip(ps,ijs)]
  root,_=path(x,ps[-1]);new=[rev(ps[-1])+p for p in ps]
  Br=[based(root,p,ij) for p,ij in zip(new,ijs)]
  assert deg34(Bs)==deg34(Br)
  Bc=[]; Bcorr=[]
  for pp,ij in zip(new,ijs):
    cc=canonical(pp);y,T=path(root,pp);z,S=path(root,cc)
    assert y==z
    Q=pmul(T,pc(S));B=based(root,cc,ij);C=pmul(pmul(Q,B),pc(Q))
    assert C==based(root,pp,ij)
    assert C[1][1:]==B[1][1:]
    assert C[2][1:]==add(B[2][1:],br(Q[1][1:],B[1][1:]))
    Bc.append(B);Bcorr.append(C)
    checks+=4
  assert deg34(Bs)==deg34(Bcorr)
  assert deg34(Bs)[0]==deg34(Bc)[0]
  checks+=3
# Exact whole invariant color rotation under proper rational SU2.
for _ in range(40):
  v=[tuple(F(r.randrange(-5,6),7) for _ in range(3)) for _ in range(4)]
  u=(F(3,5),F(4,5),F(0),F(0));h=[qmul(qmul(u,(F(0),*x)),qc(u))[1:] for x in v]
  assert det(*v[:3])==det(*h[:3])
  assert dot(v[0],v[2])*dot(v[1],v[3])==dot(h[0],h[2])*dot(h[1],h[3])
  checks+=2
# Actual common hull indicator implies each old domain; difference
# never evaluates an old term outside old valid domain.
for old in product([0,1],repeat=4):
 for added in product([0,1],repeat=2):
  common=__import__('math').prod(old+added)
  for a in old:
   f=F(r.randrange(-9,10),5)
   assert a*f==common*f+(a-common)*f
   if a-common: assert a==1 and common==0
   checks+=2
print("PASS",checks,"exact multiplicity/color/physical path reroot/correction and mask identities")
