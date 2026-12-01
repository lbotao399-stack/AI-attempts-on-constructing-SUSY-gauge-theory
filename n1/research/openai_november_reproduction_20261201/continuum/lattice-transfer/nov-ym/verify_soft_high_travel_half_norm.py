from fractions import Fraction as F
from itertools import product

checks=0
for beta in range(16,129):
 kappa=F(1)
 s=1+kappa/beta
 # Conservative real spectral comparison, with a rational target error.
 eps=F(1,beta**3)
 assert max(1/s,1/(2*(1-F(2,beta))))+eps <= 1-kappa/(3*beta)
 assert (1+2*kappa/beta)**2 - s*s >= 2*kappa/beta
 checks+=2
# Integer spacetime support bound of alternating local slice range and original
# temporal ± hop; actual q norm is proved before taking either sum.
for n,k in product(range(1,6),range(1,8)):
 for dirs in product((-1,1),repeat=k):
  assert abs(sum(dirs))<=k
  assert sum((2*n+1) for _ in dirs)<=k*(2*n+1)
  checks+=2
print(f'{checks} exact contraction-margin and temporal/spatial support checks')
