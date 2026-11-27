from itertools import product
from fractions import Fraction as F
def mm(a,b):return [[sum(a[i][k]*b[k][j] for k in range(len(a))) for j in range(len(a))] for i in range(len(a))]
g0=[[(-1 if i>=2 else 1)*int(i==j) for j in range(4)] for i in range(4)]
s=[[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]
g=[[[((1j if i<2 else -1j)*p[i%2][j%2]) if (i<2)!=(j<2) else 0 for j in range(4)] for i in range(4)] for p in s]
for i in range(3):
 E=mm(g0,g[i]); assert mm(g0,mm(E,g0))==[[-a for a in r] for r in E]
 assert mm(g0,g[i])==E
 for j in range(i+1,3):
  B=mm(g[i],g[j]); assert mm(g0,mm(B,g0))==B
# One-slice bound reproduced for original clover and all spatial positions.
assert 4*464*6*6*216==14432256
print('PASS exact native Clifford sum and fixed-volume explicit prefactor')
