from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
L,J=3,4
c=Counter({0:1})
for j in range(J):
 n=Counter()
 for x,m in c.items():
  for r in (-1,0,1):n[x+r]+=m
 c=n
M=43**4
a=F(1,M)
def weight(x): return F(prod(c[i] for i in x),3**16)
def minus(x):
 return x[1:]==(0,0,0) and -2<=x[0]<=0
mass=sum(weight(x) for x in product(range(-4,5),repeat=4) if minus(x))
assert mass==F(308655,43046721)
# With transverse-shifted site roots, both axial frames are identity.
# Connector is the actual straight three-link Wilson transport.
best_cost=2*mass
assert best_cost>F(1,1000)
# At V=+I and z=(log 2)/2, e^{-z price(Q)}=1 or 1/2.
raw=(1-mass)+mass/2
p=(mass/2)/raw
score_minus_norm_term=-2*p
mark_score_cov=-2*p*(1-p)
w=weight((2,4,4,4))
# Uniform exact positivity when this predictor alone is kept after summing sites:
# the same min bound holds in every site configuration. Uses shared Z only.
site_sum_lower=min(a,w)/2
assert site_sum_lower>0 and mark_score_cov<0
print('fallback -I predictor mass:',mass)
print('best cost:',best_cost,'> predictor_cut 1/1000')
print('Z times one-edge marginal likelihood:',raw)
print('posterior -I predictor mass:',p)
print('marginal score minus common -dlogZ/dz:',score_minus_norm_term)
print('mark-score covariance correction:',mark_score_cov,float(mark_score_cov))
print('Z times retained-positive-tag site-summed likelihood lower:',site_sum_lower)
