import math
from random import Random
R=Random(121)
def mul(a,b):
 w,x,y,z=a;v,p,q,r=b
 return(w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def exp(v,s):
 r=math.sqrt(sum(x*x for x in v))*s
 return (math.cos(r),*(x*math.sin(r)*s/r if r else 0 for x in v))
def ch(a):return math.sqrt(sum((x-y)**2 for x,y in zip(a,(1,0,0,0))))
for _ in range(2000):
 rout=R.uniform(.001,.1);s=R.random()
 a,b=[[R.uniform(-1,1)for _ in range(3)]for _ in range(2)]
 def fit(x):r=math.sqrt(sum(y*y for y in x));return [y*2*rout/max(r,1)for y in x]
 A,B=exp(fit(a),s),exp(fit(b),s);U=mul(A,B)
 assert ch(A)<=2*rout+1e-13 and ch(B)<=2*rout+1e-13 and ch(U)<=4*rout+1e-13
 assert ch(mul(U,(B[0],-B[1],-B[2],-B[3])))<=2*rout+1e-13
print('PASS 2000 fixed-seed radial copy chord diagnostics (analytic unitary triangle bound in note).')
