from fractions import Fraction as F
from itertools import product
xs=list(product((0,1),repeat=4))
step=lambda x,k:tuple((v+(i==k))%2 for i,v in enumerate(x))
edges=[(x,k,step(x,k)) for x in xs for k in range(4)]
a=(0,0,0,0); b=(1,0,0,0); c=(0,1,0,0); d=(1,1,0,0)
R={a,b,c,d}
count=lambda x,y:sum({u,v}=={x,y} for u,k,v in edges)
assert [count(a,b),count(a,c),count(b,d),count(c,d),count(a,d),count(b,c)]==[2,2,2,2,0,0]
assert sum((u in R)!=(v in R) for u,k,v in edges)==16
def pair(a,b):return F(a==b,4)
# ac uses i, bd j, ab k, cd l, one exact contraction at each center.
loop=sum(pair(i,k)*pair(j,k)*pair(i,l)*pair(j,l)
   for i,j,k,l in product(range(4),repeat=4))
assert loop==F(1,64) and 4*loop==F(1,16)
z=F(1,10**7)
assert 48*z<F(1,2)  # e^x <= 1/(1-x) < 2
assert F(4*48**3,6)*z<F(1,128)
print("PASS native four-center edge evidence, cycle coefficient 1/16, strict diagnostic remainder")

