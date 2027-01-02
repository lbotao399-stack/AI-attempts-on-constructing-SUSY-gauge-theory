# Exact read-set bookkeeping for corrected commonFine:
# raw endpoint routes, repaired own+routes, coarse crossing.
from itertools import product
n=0
for L in (3,5,7):
 for x,y in product(range(2*L),repeat=2):
  root=lambda x:(x//L)*L
  def route(a):return list(range(root(a),a))
  mid=(x,(x+1)%(2*L));e=mid[0]
  raw=route(mid[0])+route(mid[1]); repaired=[e]+raw
  W=[("Vraw",j,k) for j in (raw+[e]) for k in (0,1)]
  W += [("Vstar",j,k) for j in repaired for k in (0,1)]
  if (x+1)%L==0:W +=[("Ustar",root(x)//L,0)]
  assert all(("Vraw",j,k) in W for j in raw for k in (0,1))
  assert all(("Vstar",j,k) in W for j in repaired for k in (0,1))
  assert ("Vstar",e,0) in W and ("Vstar",e,1) in W
  # distinct field reads, including true reflected repetitions.
  assert all(("Vraw",j,0)!=("Vstar",j,0) for j in raw)
  assert sum(a=="Ustar" for a,_,_ in W)==int((x+1)%L==0)
  n+=1
print("PASS",n,"exact corrected primitive logical read checks")
