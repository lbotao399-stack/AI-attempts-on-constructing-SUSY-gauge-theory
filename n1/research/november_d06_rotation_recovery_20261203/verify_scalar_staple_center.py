from fractions import Fraction as F
from itertools import product
def mul(q,r):
 a,b,c,d=q; e,f,g,h=r
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(qs):return tuple(sum(q[j] for q in qs) for j in range(4))
def conj(q):return (q[0],-q[1],-q[2],-q[3])
ts=((0,1,0,0),(0,0,1,0),(0,0,0,1))
Q=[(F(1),0,0,0),(F(-1),0,0,0),(F(3,5),F(4,5),0,0),(F(3,5),0,F(4,5),0)]
ng=na=0
for stems in product(Q,repeat=6):
 K=add(stems); s2=dot(K,K)
 assert s2<=36
 for U in Q:
  z=dot(U,K); I=6-z
  grad=[dot(mul(t,U),K) for t in ts]
  assert sum(v*v for v in grad)==s2-z*z
  assert z*z<=s2 and I>=0
  for tau in (F(1,10),F(1,2),F(1),F(2)):
   if s2<tau*tau:assert I>6-tau
  g,h=Q[2],Q[3]
  KK=add([mul(mul(g,p),conj(h)) for p in stems])
  UU=mul(mul(g,U),conj(h))
  assert dot(KK,KK)==s2 and dot(UU,KK)==z
  ng+=1
for x,s,beta,chi in product((F(-1),F(-1,2),F(0),F(1,3),F(1)),
   (F(1,10),F(1),F(3),F(6)),(F(2),F(5),F(10)),(F(0),F(1,2),F(1))):
 assert 6-s*x==6-s+s*(1-x)>=s*(1-x)
 assert (1-x)*(1-x*x)<=2*(1-x)**2
 assert beta*(6-1/beta)/2==3*beta-F(1,2)
 for v,vstar,f in product(range(-1,2),repeat=3):
  assert v*f-chi*(v-vstar)*f==chi*vstar*f+(1-chi)*v*f
  na+=1
print('PASS',ng,na,'staple geometry/covariance and scalar source split checks')
