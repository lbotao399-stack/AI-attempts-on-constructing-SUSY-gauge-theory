from fractions import Fraction as F
from itertools import product
from math import prod
def E(h,j,A):
 a=b=F(0); N=len(h)
 for x in product((-1,1),repeat=N):
  w=prod((1+h[i]*x[i])*(1+j[i]*x[i]*x[(i+1)%N]) for i in range(N))
  assert w>0
  a+=w*prod(x[i] for i in A);b+=w
 return a/b
z=[F(0)]*6
j=list(map(F,('1/2','1/3','1/4','1/5','1/6','1/7')))
h=list(map(F,('1/3','0','1/4','1/5','0','1/6')))
marks=((2,), (1,2), (5,0,1,2))
assert E(z,j,marks[0])==0 and all(E(z,j,s)>0 for s in marks[1:])
assert all(E(h,j,s)>0 for s in marks)
print('PASS zero-field odd character vanishes, seam pair/four-character survive; nonuniform fields preserve all tested native supports')
for s in marks: print(s,E(z,j,s),E(h,j,s))
