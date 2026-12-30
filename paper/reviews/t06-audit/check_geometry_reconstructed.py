"""Reconstructed after executor reset; same exact geometry test, not original blob."""
from itertools import product
from fractions import Fraction as F
side=12;t=F(1,100000);marked=(1,1,0,0);direction=0
u=((1-t*t)/(1+t*t),2*t/(1+t*t))
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
one=(F(1),F(0));zero=(F(0),F(0))
def move(x,i,d):return tuple((z+d)%side if j==i else z for j,z in enumerate(x))
def walk(path):
 x=(0,0,0,0);z=one
 for i,d in path:
  y=move(x,i,d)
  if i==direction and (x if d==1 else y)==marked:
   z=mul(z,u if d==1 else (u[0],-u[1]))
  x=y
 return x,z
def tocell(ds):return [(i,d) for i,d in enumerate(ds) if d]
def back(p):return [(i,-d) for i,d in p[::-1]]
straight=[(0,1)]*3;s=zero;count=0
for ds in product((0,1,-1),repeat=4):
 p=tocell(ds);end,z=walk(p+straight+back(p))
 assert end==(3,0,0,0) and z in [one,u]
 count+=z==u;s=add(s,z)
assert count==3 and s==(78+3*u[0],3*u[1])
assert walk(straight)[1]==one and s[1]!=0
assert 4*t*t/(1+t*t)<F(1,1000000)
print('PASS reconstructed: strict admissible field, straight I, crossingSum=78I+3U != I after normalization')
