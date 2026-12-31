import sympy as s
# Order chi1,chi2,eta1,eta2,lambda1,lambda2, all anticommuting.
def add(*polys):
 d={}
 for p in polys:
  for a,v in p.items():d[a]=s.expand(d.get(a,0)+v)
 return {a:v for a,v in d.items() if v!=0}
def scale(a,p):return {i:s.expand(a*v) for i,v in p.items() if a*v!=0}
def mul(a,b):
 d={}
 for i,x in a.items():
  for j,y in b.items():
   if i&j:continue
   sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(6) if i>>k&1)
   d=add(d,{i|j:sign*x*y})
 return d
def ex(p):
 a=b={0:s.Integer(1)}
 for n in range(1,4):
  b=scale(s.Rational(1,n),mul(b,p))
  a=add(a,b)
 return a
def quad(v,A,z):
 return add(*(scale(A[i,j],mul(x,y)) for i,x in enumerate(v) for j,y in enumerate(z)))
C=s.Matrix([[0,1],[-1,0]])
L=s.Integer(3); m=s.Integer(2); M=m+1; A=1/M
vs=[{1<<i:s.Integer(1)} for i in range(6)]
chi,eta,lam=vs[:2],vs[2:4],vs[4:]
d=[add(x,scale(-1/s.sqrt(L),y)) for x,y in zip(chi,lam)]
I=add(scale(-m/2,quad(lam,C,lam)),scale(-L/2,quad(d,C,d)),quad(eta,s.eye(2),lam))
B={i^48:x for i,x in ex(I).items() if i&48==48}
body=B[0]
lhs=scale(1/body,B)
J=add(scale((-L+L*A)/2,quad(chi,C,chi)),scale(s.sqrt(L)*A,quad(eta,s.eye(2),chi)),scale(-A/2,quad(eta,C.inv(),eta)))
rhs=ex(J)
assert lhs==rhs
print('normalized Berezin integral equality; body',body,'terms',len(rhs))
print('coeffs mask->value',rhs)
for which,term in [('mixed',scale(s.sqrt(L)*A,quad(eta,s.eye(2),chi))),('contact',scale(-A/2,quad(eta,C.inv(),eta)))]:
 wrong=ex(add(J,scale(-2,term)))
 assert wrong!=lhs
 print(which,'sign flip detected')
