from itertools import product
from fractions import Fraction as F
count=0
bad=0
for nc in (1,2,3,4):
  for assign in product(range(nc),repeat=nc):
    # Owner is already complete global object; Gamma only subsets it.
    owners=list(range(nc)); n=[o+1 for o in owners]
    M=[F(2*o+1,7) for o in owners]
    for profile in product((0,1),repeat=nc):
      global_live=all(profile)
      for g in range(nc):
        os=[o for o in owners if assign[o]==g]
        local_live=all(profile[o] for o in os)
        if local_live and not global_live:bad+=1
        for lam,b in ((F(0),F(1)),(F(1,2),F(1)),(F(3,2),F(3,2))):
          a=F(11,17)
          packet=sum((M[o] for o in os),F(0))
          if local_live:
            logPrice=sum((-a*n[o]-b*M[o] for o in os),F(0))
            assert logPrice+lam*packet<=-a*sum(n[o] for o in os)
          count+=1
      assert sum(sum(n[o] for o in owners if assign[o]==g) for g in range(nc))==sum(n)
assert bad>0
print(f'exact local guard/owner ledger {count}, local-live despite global-zero {bad}')
