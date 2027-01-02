from fractions import Fraction as F
from itertools import product
# signed exact discrete affine cancellation with matrix entries represented
# componentwise by scalars; deliberately include negative endpoint offsets.
def A(x,y):return F(2*x*x-3*y*y+x*y+5*x-4*y+8)
def diff(x,y,axis):
 return A(x+1,y)-A(x,y) if axis==0 else A(x,y+1)-A(x,y)
n=0
for x,y in product(range(-20,21),repeat=2):
 # quadratic A has |second forward differences| <=6; signed path works
 r=A(x,y)-A(0,0)-x*diff(0,0,0)-y*diff(0,0,1)
 assert abs(r)<=6*(abs(x)+abs(y)+abs(x)**2+abs(y)**2)
 n+=1
# exact zero-moment cancellation for all nonzero choices of signed packet
m=0
for a,b,c in product(range(-3,4),repeat=3):
 pts=[(-1,0,a),(0,0,-2*a),(1,0,a),(0,-1,b),(0,0,-2*b),(0,1,b),(-1,-1,c),(1,1,c),(0,0,-2*c)]
 assert sum(k for x,y,k in pts)==sum(x*k for x,y,k in pts)==sum(y*k for x,y,k in pts)==0
 assert sum(A(x,y)*k for x,y,k in pts)==sum((A(x,y)-A(0,0)-x*diff(0,0,0)-y*diff(0,0,1))*k for x,y,k in pts)
 m+=1
print("PASS signed discrete remainder checks",n,"zero-moment checks",m)
