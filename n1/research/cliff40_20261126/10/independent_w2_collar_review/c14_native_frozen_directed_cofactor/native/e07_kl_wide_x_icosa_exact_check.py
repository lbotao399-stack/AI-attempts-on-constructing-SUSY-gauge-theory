from fractions import Fraction as F
from itertools import product
# phi^2=phi+1, squared "radius" 1+phi^2=2+phi.
def mul(a,b):return (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
def pw(a,n):
 z=(1,0)
 for _ in range(n):z=mul(z,a)
 return z
def df(n):
 z=1
 while n>1:z*=n;n-=2
 return z
A=[((0,0),(a,0),(0,b)) for a in (-1,1)for b in(-1,1)]+[((0,b),(0,0),(a,0)) for a in(-1,1)for b in(-1,1)]+[((a,0),(0,b),(0,0)) for a in(-1,1)for b in(-1,1)]
for k in product(range(6),repeat=3):
 if sum(k)>5:continue
 vals=[mul(mul(pw(v[0],k[0]),pw(v[1],k[1])),pw(v[2],k[2]))for v in A]
 av=tuple(F(sum(v[j]for v in vals),12)for j in range(2))
 if any(z%2 for z in k):assert av==(0,0);continue
 t=F(df(k[0]-1)*df(k[1]-1)*df(k[2]-1),df(sum(k)+1))
 assert av==tuple(t*x for x in pw((2,1),sum(k)//2))
print('all exact 56 icosahedral degree≤5 monomial checks passed')
