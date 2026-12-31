from fractions import Fraction as F
from itertools import product
from random import Random
R=Random(432)
def dist(a,b,p):d=(a-b)%p;return min(d,p-d)
def mid(x,dir,mu,n):return (2*x+int(dir==mu))%(2*n)
checks=0
for n in range(2,20):
 for a,b,d1,d2,mu in product(range(n),range(n),range(4),range(4),range(4)):
  p=2*n
  x,y=mid(a,d1,mu,n),mid(b,d2,mu,n)
  # translation and reflection of stored positive link start and direction
  assert dist(x,y,p)==dist((x+2)%p,(y+2)%p,p)
  ar=(-a-int(d1==mu))%n;br=(-b-int(d2==mu))%n
  assert mid(ar,d1,mu,n)==(-x)%p and mid(br,d2,mu,n)==(-y)%p
  checks+=1
for _ in range(500):
 n=R.randrange(1,12);r=R.randrange(1,12)
 A=[[F(R.randrange(-4,5),7)for _ in range(n)] for _ in range(r)]
 f=[F(R.randrange(-3,4),5)for _ in range(r)]
 status=[R.randrange(3)for _ in range(n)] # 0 tree,1 active,2 frozen
 selected=[bool(R.randrange(2))for _ in range(r)]
 z=[F(R.randrange(-3,4),3)for _ in range(n)]
 frozen=[F(R.randrange(-3,4),5)for _ in range(n)]
 L=[[A[i][j] if selected[i] else 0 for j in range(n)]for i in range(r)]
 F0=[(f[i]+sum(A[i][j]*frozen[j]for j in range(n)if status[j]==2))if selected[i]else 0 for i in range(r)]
 for i in range(r):
  exact=(f[i]+sum(A[i][j]*(z[j] if status[j]==1 else frozen[j] if status[j]==2 else 0)for j in range(n))) if selected[i]else 0
  assert F0[i]+sum(L[i][j]*z[j] for j in range(n)if status[j]==1)==exact
  checks+=1
 G=[[sum(L[i][j]*L[i][k] for i in range(r))if status[j]==status[k]==1 else F(j==k) if status[j]!=1 else F(0)for k in range(n)]for j in range(n)]
 for j in range(n):
  if status[j]!=1:assert G[j]==[F(j==k)for k in range(n)]
print('PASS',checks,'doubled physical midpoint seam/reflection and active+frozen affine identity, inactive Gram completion')
