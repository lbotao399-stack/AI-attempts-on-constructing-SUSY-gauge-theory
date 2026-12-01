from fractions import Fraction as F
from itertools import product
# Scalar common inequalities after dropping positive forms: no commutativity
# needed before applying these coefficients to positive W and D0*D0.
b,b1,lam,c1=F(1),F(3,2),F(2),F(8)
checks=0
for beta in range(64,257):
 for m in (-b/beta,-b/(2*beta),F(0),b/(2*beta),b/beta):
  A=lam-c1*lam*lam/(2*beta)
  assert A>0
  w=1+2*m*A
  rho=min(w,A/lam)
  assert rho*b1/beta+m >= F(1,4)/beta
  assert c1/(4*beta)+m >= F(1,beta)
  assert 1+lam*m>0
  checks+=4
# Exact noncommuting rational R* relation and "subtract norm" inequality
# are not inferred from the scalar fixture above.
print(f"{checks} exact signed/contact coefficient and mass-margin checks")
