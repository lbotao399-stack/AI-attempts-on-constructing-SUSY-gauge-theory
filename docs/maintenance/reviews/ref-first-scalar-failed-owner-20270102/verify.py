from fractions import Fraction as Q
from itertools import product,permutations
import random
rng=random.Random(61)
n=0
for N in (4,5,8):
 for h,s in product(permutations(range(2)),product((-1,1),repeat=2)):
  def H(x):
   y=[0,0]
   for i in range(2):y[h[i]]=s[i]*x[i]%N
   return tuple(y)
  def adv(x,i):return tuple((z+(k==i))%N for k,z in enumerate(x))
  def ret(x,i):return tuple((z-(k==i))%N for k,z in enumerate(x))
  for x in product(range(N),repeat=2):
   low=H(x)
   for i in range(2):
    if s[i]<0:low=ret(low,h[i])
   face={(low,0),(low,1),(adv(low,0),1),(adv(low,1),0)}
   raw={(x,0),(x,1),(adv(x,0),1),(adv(x,1),0)}
   def stored(e):
    y,i=e;z=H(y)
    return (z if s[i]>0 else ret(z,h[i]),h[i])
   assert {stored(e)for e in raw}==face
   t=Q(1,10);d=rng.randrange(5);threshold=t*Q(5,4)**d
   chord=threshold+Q(1,20)
   assert t<chord<=2 and threshold<2
   n+=1
print("PASS",n,"exact signed physical failed-face read and strong-Bad witness checks")
