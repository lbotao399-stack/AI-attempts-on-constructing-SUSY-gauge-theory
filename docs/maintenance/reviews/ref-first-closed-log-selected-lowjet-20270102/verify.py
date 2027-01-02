from fractions import Fraction as Q
import random
r=random.Random(420)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mm(A,x):return [dot(a,x)for a in A]
def F(H,a,b):
 x=a+b
 return dot(x,mm(H,x))/2
n=0
for _ in range(100):
 def v(k):return [Q(r.randrange(-6,7),9)for _ in range(k)]
 a=v(3);b=v(2);da=v(3);z=v(3)
 H=[[Q(0)for j in range(5)]for i in range(5)]
 for i in range(5):
  for j in range(i+1):H[i][j]=H[j][i]=Q(r.randrange(-5,6),7)
 # Centered two-point law has exact covariance z z^T.
 g=Q(1,11);beta=Q(121);a_bar=[x+y for x,y in zip(a,da)]
 zp=[g*x for x in z]
 lhs=(F(H,[x+y for x,y in zip(a_bar,zp)],b)+F(H,[x-y for x,y in zip(a_bar,zp)],b))/2-F(H,a,b)
 C=[[x*y for y in z]for x in z]
 rhs=F(H,a_bar,b)-F(H,a,b)+sum(H[i][j]*C[j][i]for i in range(3)for j in range(3))/(2*beta)
 assert lhs==rhs;n+=1
print("PASS",n,"exact selected/ideal quadratic scalar expectation identities")
