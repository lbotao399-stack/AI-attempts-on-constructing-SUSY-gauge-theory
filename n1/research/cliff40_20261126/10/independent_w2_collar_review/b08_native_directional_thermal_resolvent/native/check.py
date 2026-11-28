from fractions import Fraction as F
for s in (F(1,7),F(2,3),F(2)):
 for l in (F(0), F(1,1000),F(1),F(3)):
  v=(l+s)**-9
  assert l*v*v==(l+s)**-17-s*(l+s)**-18
  assert l*v*v>=0
  assert 0<=l**9*v<=1
assert F(36-2,4)==F(17,2) and 2*(9-F(17,2))==1
print('PASS native N36 filter exponent and positive directional inverse-spectral norm')
