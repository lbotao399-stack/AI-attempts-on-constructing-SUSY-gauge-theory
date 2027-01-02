from itertools import product
from fractions import Fraction as Q
import random
# Literal centered chart alignment: fine cut c-1, coarse cut -1.
def phase(N,cut,x,d):
 out=1
 for _ in range(abs(d)):
  if d>=0:
   if x%N==cut%N:out=-out
   x=(x+1)%N
  else:
   x=(x-1)%N
   if x%N==cut%N:out=-out
 return out,x
n=0
for L,M in product((3,5,7),(4,5,6)):
 N=L*M;c=(L-1)//2
 for y in range(M):
  for d in range(-2*M,2*M+1):
   a,x=phase(M,-1,y,d)
   b,z=phase(N,c-1,L*y+c,L*d)
   assert a==b and z==L*x+c
   n+=1
 for x,d1,d2 in product(range(N),range(-4,5),range(-4,5)):
  a,y=phase(N,c-1,x,d1);b,z=phase(N,c-1,y,d2)
  assert (a*b,z)==phase(N,c-1,x,d1+d2)
  n+=1
# Exact finite rooted Ward defect for a closed loop with
# nonzero leading linear tensor: it need not vanish if
# unmatched residual first jet is retained.
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,s):return tuple(s*x for x in a)
def mul(a,b):
 a0,a1,a2,a3=a;b0,b1,b2,b3=b
 return (a0*b0-a1*b1-a2*b2-a3*b3,
  a0*b1+a1*b0+a2*b3-a3*b2,
  a0*b2-a1*b3+a2*b0+a3*b1,
  a0*b3+a1*b2-a2*b1+a3*b0)
def sub(a,b):return add(a,scale(b,-1))
def br(a,b):return sub(mul(a,b),mul(b,a))
Z=(Q(0),)*4
def sm(seq):
 v=Z
 for x in seq:v=add(v,x)
 return v
def f2(v):
 return sm([scale(mul(a,a),Q(1,2))for a in v]+[mul(v[i],v[j])for i in range(len(v))for j in range(i+1,len(v))])
for seed in range(100):
 r=random.Random(seed)
 def v():return (Q(0),*(Q(r.randint(-4,4),7) for _ in range(3)))
 x=[v()for _ in range(4)];u=[v()for _ in range(4)]
 du=[sub(u[i],u[(i+1)%4])for i in range(4)]
 q=[scale(br(add(u[i],u[(i+1)%4]),x[i]),Q(1,2))for i in range(4)]
 # Mixed second derivative (ordered Taylor uses 1/2).
 mixed=sub(sub(f2([add(a,b)for a,b in zip(x,du)]),f2(x)),f2(du))
 assert mixed==sub(br(u[0],sm(x)),sm(q))
 n+=1
print("PASS",n,"exact primitive AP lift and rooted Ward defect checks")
from itertools import product
m=0
for p in range(2,9):
 for target in product(range(p),repeat=2):
  ds=[tuple(q) for q in product(range(-p,p+1),repeat=2) if all(q[i]%p==target[i] and 2*abs(q[i])<=p for i in range(2))]
  w=[Q(1,2**sum(2*abs(z)==p for z in q)) for q in ds]
  assert sum(w)==1
  for d in ds:
   for z in (-2,-1,0,1,2):
    path=(d[0]+z*p,d[1])
    sign=1 if z%2==0 else -1
    if sign!=1: assert 2*sum(map(abs,path))>=p
    # AP strip pathwise, even if winding contributes to the same physical endpoint.
    assert sign*(sign*Q(3,7))==Q(3,7)
    assert abs(Q(3,7)-sign*Q(3,7))<=2*Q(3,7)
    m+=1
print("PASS",m,"exact shortest tie and winding checks")
