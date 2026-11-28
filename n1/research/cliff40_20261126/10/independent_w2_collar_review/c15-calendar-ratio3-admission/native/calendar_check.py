from fractions import Fraction as F
from itertools import product, permutations
from math import ceil
# Literal History.lean: logCost and fitsPatch use fine m+1 side.
n_c,L,J=4,3,4
n_f=L*n_c
assert n_f==12 and n_c%4==n_f%4==0
assert 2+F(69,10)<2+2*F(346,100) and F(346,100)**2<12
assert F(89,10)**16>3
u=F(89,10)**16
l=int(u)+1
if l%2==0:l+=1
assert l>u and l-2<=u
assert ceil(F(100*((J+3)*l+1),4*l))*4==704
assert n_f<100*((J+3)*L+1)
assert 1-(F(245,100)+F(1415,1000))/4>F(1,32)
assert F(245,100)**2>6 and F(1415,1000)**2>2
assert F(1,32)-F(1,2592)>F(3,100)
def ap_t(t):return -1 if t%12==11 else 1
def eta(t):return -1 if t%12==0 else 1
for t in range(12):
 assert ap_t(t)==eta(t)*eta(t+1)*ap_t(-t-1)
cells=list(product(range(0,n_f,L),repeat=4))
off=list(product((-1,0,1),repeat=4))
pts={tuple((c[i]+o[i])%n_f for i in range(4)) for c,o in product(cells,off)}
assert len(pts)==n_f**4 and len(cells)*len(off)==len(pts)
for t in range(0,12,3):
 for dt in (-1,0,1):
  a=ap_t(t if dt==1 else t-1) if dt else 1
  t_r=(-t)%12
  b=ap_t(t_r if dt==-1 else t_r-1) if dt else 1
  assert a==eta(t)*eta(t+dt)*b
print('stage-only geometry:',n_f,n_c,'native flat AP lower',F(1,32)-F(1,2592))
print('true Fits necessary odd ratio >=',l,'and at J=4 geometric coarse >=704')
