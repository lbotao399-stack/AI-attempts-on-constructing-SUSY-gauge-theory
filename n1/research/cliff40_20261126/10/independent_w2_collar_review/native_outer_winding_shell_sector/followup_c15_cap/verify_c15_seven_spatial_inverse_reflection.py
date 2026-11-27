from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod,factorial
from functools import lru_cache
W=Counter(map(sum,product((-1,0,1),repeat=4)))
P=[[sum(n for x,n in W.items() if (c+x)%6==y) for y in range(6)] for c in range(6)]
C=[sum(r%6==s for r in range(-21,22)) for s in range(6)]
ST=((0,0,0),)+tuple(tuple(s%6 if i==j else 0 for i in range(3)) for j in range(3) for s in (-1,1))
def ff(t):return (t-2)//6
@lru_cache(None)
def groups(c):
 counts=Counter()
 for mask in product((0,1),repeat=3):
  B=[j for j in range(3) if mask[j]]; A=[j for j in range(3) if not mask[j]]
  perm=factorial(len(B))*factorial(len(A))*43**len(B)
  # fraction denominator 81^4, counting temporal target and all spatial target coordinates.
  for rr in product(range(6),repeat=len(A)):
   m=perm*prod(C[r] for r in rr)
   feat=sum(prod(P[c[j+1]][x[j]] for j in B)*81**len(A) for x in ST if all((c[j+1]+r)%6==x[j] for j,r in zip(A,rr)))
   for r0 in range(-21,22):
    tm=sum(w for v,w in W.items() if ff(c[0]+v)!=ff(c[0]+r0))
    counts[feat*tm]+=m
 assert sum(counts.values())==43**4*24
 return dict(counts)
Q=[]
for c in product((0,3),repeat=4):
 for a in range(1,4):
  if c[a]!=0:continue
  d=tuple(c[j]+(3 if j==a else 0) for j in range(4))
  # exact two marked positive spatial links
  if a==1 and c[2:]==(0,0):continue
  g,h=groups(c),groups(d)
  p=sum(u*v for x,u in g.items() for y,v in h.items() if 4*(x+y)>=81**4)
  Q.append(F(p,(43**4*24)**2))
print([float(x) for x in Q])
print(len(Q),float(sum(Q)),sum(Q),27-float(sum(Q))/2)
from math import factorial
I=(F(1),F(0),F(0),F(0));T=(F(0),F(0),F(0),F(1))
def qmul(p,q):
 a,b,c,d=p;e,f,g,h=q
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def neg(q):return tuple(-a for a in q)
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def st(x,a,s):return tuple(v+(s if j==a else 0) for j,v in enumerate(x))
def mod(x):return tuple(a%6 for a in x)
def refc(x):return ((3-x[0])%6,*x[1:])
def refv(x):return (-x[0],*x[1:])
q0=(F(3,5),F(4,5),F(0),F(0));q1=(F(3,5),F(0),F(4,5),F(0))
assert qmul(q0,q1)!=qmul(q1,q0)
def u(x,a,new):
 if a or x[0]%6!=1:return I
 xx=mod(x)[1:]
 z=q0 if xx==ST[0] else q1 if xx==ST[1] else T
 return neg(inv(z)) if new else z
def walk(x,y,order,new):
 acc=I
 for a in order:
  s=1 if y[a]>x[a] else -1
  for _ in range(abs(y[a]-x[a])):
   z=st(x,a,s)
   f=u(x,a,new) if s==1 else inv(u(z,a,new))
   acc=qmul(acc,f);x=z
 assert x==y
 return acc
centers=list(product((0,3),repeat=4))
tags={c:((j-4,-3+j%3,2-j%4,j%5),tuple((a+j)%4 for a in range(4))) for j,c in enumerate(centers)}
newtags={refc(c):(refv(r),o) for c,(r,o) in tags.items()}
def frame(c,v,tag,new):
 r,o=tag;r=add(r,c)
 return qmul(inv(walk(r,c,o,new)),walk(r,add(c,v),o,new))
def conn(c,a,v,tt,new):
 w=mod(st(c,a,3))
 x=frame(c,v,tt[c],new); y=frame(w,v,tt[w],new)
 p=walk(add(c,v),st(add(c,v),a,3),[a],new)
 return qmul(qmul(x,p),inv(y))
for c,a,v in product(centers,range(4),[(0,0,0,0),(3,-4,1,2),(-4,3,0,1)]):
 d=mod(st(c,a,3))
 val=conn(c,a,v,tags,False)
 if a:
    assert conn(d,a,v,tags,False)==inv(val)
    assert conn(refc(c),a,refv(v),newtags,True)==val
 else:
    cnew=refc(d); new=conn(cnew,a,refv(v),newtags,True)
    assert new==(neg(inv(val)) if cnew[0]==0 else inv(val))
h2=27-sum(Q)/2
assert h2==F(27)-F(2839786660517,6523646666568)
assert h2>F(26564,1000)
w0=F(1,10)+F(102,1000)/F(776,1000)
w1=F(1,10)+F(279,10000)/F(776,1000)
for d0,d1,l in ((F(14,100),F(187,1000),179),(F(124,1000),F(151,1000),185)):
 s=F(20249,100000)*h2-w0*d0-6*w1*d1
 assert sum(s**k/factorial(k) for k in range(30))>l
AL=F(348,1000)*179; CL=F(4316,10000)*185
AU=F(5684,10000)*F(142,100)*6412;CU=F(652,1000)*F(142,100)*6140
assert AL/(AL+CU)>F(108,10000)
assert AU/(AU+CL)<F(98481,100000)
assert AU/(AU+CL)<F(99,100)
print('PASS exact route reflection, native weighted fallback histogram, and true seven-star .99 gate')
from pathlib import Path
import hashlib
d=Path(__file__).resolve().parent
for f,sha in (
 ('verify_c15_seven_root_favorable.py','5154fa88e5992ce0b628ee65abb99acb18f21c12457ef118fc87109ff97d8e1d'),
 ('verify_c15_native_black_tangent_lower.py','ec8818e49870d5e75792695975c4d364b6dedf319a10ef537e4d708903d93ea5'),
 ('verify_c15_native_mark_trace_parity.py','11b46577794884ff98b7459a4cb79e9d282e47c01ce5bafa461418454f0a73ef'),
 ('verify_c15_seven_weighted_strict.py','1a18a6c5a78d10235bc3eebfbff6c953b4056d2f830e50b0228828972a224563')):
 assert hashlib.sha256((d/f).read_bytes()).hexdigest()==sha
print('PASS dependency SHA bindings')
