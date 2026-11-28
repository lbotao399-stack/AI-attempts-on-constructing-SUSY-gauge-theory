import sympy as s
from fractions import Fraction as F
from math import factorial,comb
from json import dumps
I=s.I; eye=s.eye(2);O=s.zeros(2)
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
g0=s.diag(1,1,-1,-1)
g=[g0]+[(O.row_join(I*z)).col_join((-I*z).row_join(O))for z in sig]
C=g0*g[2]
assert C.T==-C and all(z.T*C==-C*z for z in g)
P=(s.eye(4)-g0)/2
assert (C*P).rank()==2
assert C*((s.eye(4)+g0)/2)==(C*P).T*(-1)
x,y,z,w=s.symbols('x y z w',real=True)
a=s.Matrix([y,z,w]);cross=s.Matrix([[0,-w,z],[w,0,-y],[-z,y,0]])
R=(x*x-a.dot(a))*s.eye(3)+2*a*a.T+2*x*cross
sphere=x*x+y*y+z*z+w*w-1
def rem(q):return s.rem(s.expand(q),sphere,x)
assert all(rem(t)==0 for t in R.adjugate()-R.T)
assert rem(R.det()-1)==0
A=[x,y,z,w]
D=[[-y,x,-w,z],[-z,w,x,-y],[-w,-z,y,x]]
def X(f,vec):return s.expand(sum(s.diff(f,z)*d/2 for z,d in zip(A,vec)))
def cas(f):return s.expand(sum(X(X(f,d),d) for d in D))
for n in range(6):
 f=s.expand((x+I*y)**n)
 assert s.expand(cas(f)+F(n*(n+2),4)*f)==0
for J in [range(6),[0,2,4]]:
 for n in J:
  for k in J:
   p=s.prod(F(j*(j+2)-k*(k+2),j*(j+2)-n*(n+2))for j in J if j!=n)
   assert p==int(k==n)
def haar(k):
 if k%2:return F(0)
 n=k//2
 return F(comb(2*n,n),(n+1)*4**n)
for n in range(6):
 p=s.Poly(s.chebyshevu(n,x),x)
 for j in range(20):
  lhs=sum(F(int(c))*haar(j+k)for (k,),c in p.terms())/((n+1)*factorial(j))
  k=(j-n)//2
  rhs=F(1,2**j*factorial(k)*factorial(n+k+1)) if j>=n and (j-n)%2==0 else 0
  assert lhs==rhs
assert F(100,99)*231*F(201,100)/F(314,100)<150
assert F(15,16)**200<F(1,2**18)
assert (69*36**3)//200==16096
print(dumps(dict(native_temporal_color_copies=2,quaternion_degree_cofactor=4,
 max_marked_degree=5,zonal_projections=[3,6],positive_conditional_constant=150,
 N36_tail_exp_at_2_pow_minus_27=16096,scope='original conditional identities only'),sort_keys=True))
