from fractions import Fraction as Q
import random
rng=random.Random(521)
n=0
for _ in range(500):
 m=rng.randrange(1,9)
 js={j:Q(rng.randrange(-5,6),7)for j in range(m)}
 keep={j for j in js if rng.randrange(2)}
 raw=[]
 for k in range(rng.randrange(0,17)):
  a=Q(rng.randrange(-8,9),5)
  j=rng.randrange(m)
  b=Q(rng.randrange(-8,9),3)
  # One structural matching label per raw; can be numeric zero.
  raw.append((a,j,b))
 parts=[(a-(b if j in keep else 0)) for a,j,b in raw]
 res={j:js[j]-sum(b for a,k,b in raw if k==j)for j in keep}
 assert sum(parts)-sum(res.values())==sum(a for a,j,b in raw)-sum(js[j]for j in keep)
 # All direct and ell matches use structural keep, independently of numeric a.
 assert len(parts)==len(raw) and len(res)==len(keep)
 n+=len(parts)+len(res)+1
print("PASS",n,"exact finite residual/scalar equality checks")
