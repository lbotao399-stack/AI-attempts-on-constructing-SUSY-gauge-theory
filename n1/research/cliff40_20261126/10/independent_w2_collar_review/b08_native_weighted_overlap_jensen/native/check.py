from fractions import Fraction as F
g=F(1,2593)
assert F(1,2**41)<g/F(10**6)
assert 4*1547934105600*3>2**44
beta=F(2**44)
assert F(3,2)/(1-F(3,4)/beta)<2
# Exact Markov two-state verification of scaled Jensen gap via centered variance.
for a in (F(1,3),F(5,9)):
 for x,y in ((F(2),F(-7)),(F(1,3),F(2,5))):
  z=a*x+(1-a)*y
  assert a*x*x+(1-a)*y*y-z*z == a*(x-z)**2+(1-a)*(y-z)**2
print('PASS exact finite β comparator and Markov-Jensen variance identity')
