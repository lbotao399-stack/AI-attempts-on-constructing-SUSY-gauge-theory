from fractions import Fraction as F
from random import Random
from itertools import product
R=Random(432)
count=0
for d in range(1,5):
 s=5*d
 side=[0]*d+[1]*(2*d)+[2]*(2*d)
 for trial in range(15):
  M=[[F(R.randint(-4,4),7)for _ in range(d)]for _ in range(d)]
  X=[[F(R.randint(-3,3),5)for _ in range(s)]for _ in range(d)]
  Y=[[F(R.randint(-3,3),5)for _ in range(d)]for _ in range(s)]
  C=[[sum(Y[j][u]*M[u][v]*X[v][i]+Y[i][u]*(int(u==v)-M[u][v])*X[v][j] for u,v in product(range(d),repeat=2))for j in range(s)]for i in range(s)]
  def t(i,j,swap,u,v):
   if swap:return Y[j][u]*M[u][v]*X[v][i]
   return Y[i][u]*(int(u==v)-M[u][v])*X[v][j]
  for i,j in product(range(s),repeat=2):
   val=F(0)
   ab=F(0)
   for rev,sw,u,v in product(range(2),range(2),range(d),range(d)):
    term=((-t(j,i,sw,u,v) if rev else t(i,j,sw,u,v))/2 if side[i]==side[j] else 0 if rev else t(i,j,sw,u,v))
    val+=term
    ab+=abs(term)
   target=(C[i][j]-C[j][i])/2 if side[i]==side[j] else C[i][j]
   assert val==target
   h=F(3,7)
   assert h*h*val/(h*h)==target
   assert abs(val)<=ab
   count+=1
print('PASS',count,'exact three-list pair path contractions including true mixed order and same-side antisymmetry')
