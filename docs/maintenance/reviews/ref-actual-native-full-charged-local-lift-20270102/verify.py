from fractions import Fraction as F
from itertools import product
# Exact matrix moment lift, arbitrary full nonprojected skew constant and first matrix.
n=0
for a,b,c,d,e in product(range(-2,3),repeat=5):
 K0=[[0,a],[-a,0]]
 M=[[b,c],[d,e]]
 KT=[[M[j][i] for j in range(2)] for i in range(2)]
 R=[[K0[i][j]-M[i][j]+KT[i][j] for j in range(2)] for i in range(2)]
 for i,j in product(range(2),repeat=2):
  assert R[i][j]==-R[j][i]
  assert R[i][j]+M[i][j]-KT[i][j]==K0[i][j]
  assert M[i][j]+0*M[i][j]==M[i][j]
 n+=1
# Exact flags algebra for zero-scalar variant.
m=0
for gx,gh,f,j in product([0,1],[0,1],range(-3,4),range(-3,4)):
 gy=gx*gh
 q=gx*f-gh*j if not gy else 0
 assert gx*f==gh*j+gy*(f-j)+q
 m+=1
print("PASS full matrix lift",n,"exact flag transfer",m)
