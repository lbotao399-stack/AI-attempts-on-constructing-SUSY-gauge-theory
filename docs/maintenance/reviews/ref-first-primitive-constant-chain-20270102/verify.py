from itertools import product
from fractions import Fraction as F
n=0
for d,b,k,a,at,delta,W,K,t in product((F(1,3),F(5,7)),(F(1,5),F(7,9)),(F(1,7),F(3,5)),(F(1,6),F(1)),(F(1,2),F(1)),(F(1,8),F(1,4)),(F(2),F(8)),(0,5,17),(F(0),F(1,123))):
 c=min(d*delta**2,b,k*W**2,a*at**2)/(8*(K+1))
 assert c>0 and c*(K+1)<=d*delta**2/4 and c*(K+1)<=b/4 and c*(K+1)<=k*W**2/4
 assert c*(K+1)*t*t<=a*(at*t)**2/4
 for Lfc,Lnc in ((F(0),F(0)),(F(3,17),F(18)),(F(9),F(25))):
  mu=min(a*at/4,b/(8*max(1,Lfc)),k*W/(4*max(1,Lnc)))/2
  assert mu>0 and mu*t<=a*at*t/4 and mu*2*Lfc<=b/4 and mu*Lnc/W<=k/4
  n+=1
print(f'PASS {n} exact scalar seed/magnitude margin checks')
