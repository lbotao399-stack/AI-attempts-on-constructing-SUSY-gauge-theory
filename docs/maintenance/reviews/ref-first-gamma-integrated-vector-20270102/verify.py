from itertools import product
from fractions import Fraction as F
n=0
for own in product((F(0),F(1,3),F(-1,2)),repeat=2):
 for rat,score,W0,W1,W2 in product((F(0),F(-1,3),F(2,3)),repeat=5):
  # Actual signed local coefficient vectors, repeated targets
  # not independent scalar integrals.
  for og in ((),(0,),(1,),(0,1)):
   p=F(1)
   for i in og:p*=own[i]
   w=[W0,W1,W2]
   vals=[p*rat*q*score for q in w]
   assert sum(map(abs,vals))==abs(p)*abs(rat)*sum(map(abs,w))*abs(score)
   if any(vals):assert p!=0
   if not p:assert not any(vals)
   n+=1
print(f'exact local all-target scalar/Wick identities {n}')
