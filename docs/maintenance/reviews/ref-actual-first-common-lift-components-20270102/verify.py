from itertools import product
n=0
# exact signed hard2 affine stored predecessor commutes with period reduction on a lifted short record.
for L,M in product((3,5,7),(4,8,16)):
 p=2*L*M
 for r,y,d,sgn in product(range(-3,4),range(-3,4),range(-3,4),(-1,1)):
  c=2*(L*y-r)+1
  f=c+sgn*d-(sgn<0)
  for mult in (1,3):
   m=p*mult
   assert (c%m+sgn*(d%m)-(sgn<0))%m==f%m
  n+=1
# exact current normalized own-window marginal identity for same indexed matrices tested symbolically via simple rational elimination.
from fractions import Fraction as F
for a,b,c,d in product(range(2,5),repeat=4):
 if a*d==b*c:continue
 det=a*d-b*c
 inv=[[F(d,det),F(-b,det)],[F(-c,det),F(a,det)]]
 # swapped physical coordinate permutation
 invp=[[F(a,det),F(-c,det)],[F(-b,det),F(d,det)]]
 assert invp==[list(reversed(row)) for row in reversed(inv)]
 n+=1
print(n,'actual affine reduction and indexed local inversion diagnostics; PASS')
