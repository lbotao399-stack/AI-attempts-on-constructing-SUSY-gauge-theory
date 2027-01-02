from itertools import product
from fractions import Fraction as F
# positive scalar envelope test: linear coefficient and bound at arbitrary positive s
cases=[(F(0),F(0)),(F(0),F(2,3)),(F(1,7),F(0)),(F(2),F(1,9))]
svals=[F(1,3),F(2),F(7,11)]
count=0
def prodv(xs):
    p=F(1)
    for x in xs:p*=x
    return p
for n in range(7):
 for xs in product(cases,repeat=n):
  for s in svals:
   linear=sum(x[1]*prodv(y[0] for i,y in enumerate(xs) if i!=j) for j,x in enumerate(xs))
   assert s*linear<=prodv(x[0]+s*x[1] for x in xs)
   count+=1
print('PASS positive marked reserve checks',count)
