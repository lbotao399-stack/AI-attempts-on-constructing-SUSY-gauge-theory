from fractions import Fraction as F
from itertools import product
def p(x):return (F(x),F(0))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[0],-a[1])
def mul(a,b):return (a[0]*b[0]+3*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def div(a,b):
 t=b[0]**2-3*b[1]**2
 return mul(a,(b[0]/t,-b[1]/t))
def cmul(a,b):
 return add(mul(a[0],b[0]),neg(mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0]))
angles=[((0,F(1,2)),p(F(1,2))),(p(0),p(1)),((0,F(-1,2)),p(F(1,2)))]
def phase(c,s,n):
 r=(p(1),p(0))
 for _ in range(abs(n)):r=cmul(r,(c,s if n>=0 else neg(s)))
 return r
def inv(t,sig):
 m=-F(1,5184); co=list(map(F,(1,F(1,2),F(-1,2),-1,F(-1,2),F(1,2))))
 total=p(0)
 for v in product(co,repeat=3):
  d=1+m+sum(1-x for x in v);h=d*d+1+sum(1-x*x for x in v)
  val=p(0)
  for c,s in angles:
   A=add(p(d),neg(c))
   u,vv=phase(c,s,t)
   val=add(val,div(add(mul(A,u),mul(p(sig),mul(s,vv))),add(p(h),mul(p(-2*d),c))))
  total=add(total,mul(p(F(2,1296)),val))
 assert total[1]==0
 return total[0]
for sig in (-1,1):
 base=[3,0]
 qrows=[x+(sig==1) for x in base]; qcols=[x+(sig==-1) for x in base]
 M=[[inv(x-y,sig)for y in qrows]for x in qcols]
 r=max(sum(abs(x) for x in row)for row in M);c=max(sum(abs(x) for x in row)for row in zip(*M))
 assert M[0][0]==M[1][1] and M[0][1]==-M[1][0]
 assert M[0][0]**2+M[0][1]**2<F(13,500)**2
 print('chirality',sig,'compress',[[float(x)for x in row]for row in M],'norm bounds',float(r),float(c))
D=2+F(8)/(1-F(26,500))
B=D/(1-D*F(8,100))
assert B<64
print('free two-defect inverse upper',float(D),'actual nonflat two-link inverse upper',float(B))
