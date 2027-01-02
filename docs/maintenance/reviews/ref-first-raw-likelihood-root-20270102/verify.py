from fractions import Fraction as F
from itertools import product,combinations
import numpy as np
# exact physical branch likelihoods, including decoder multiplicity and zero sites
for n in range(1,8):
  for k in range(1,n+1):
    l=[F(n,k) if i<k else F(0) for i in range(n)]
    assert all(0<=x<=n and abs(x-1)<=n for x in l)
    assert sum(l)/n==1 # fixed U only, not moving reverse chart
  for dec in product(range(n),repeat=3):
    l=[F(n*dec.count(i),3) for i in range(n)]
    assert all(0<=x<=n and abs(x-1)<=n for x in l)
    assert sum(l)/n==1
# incidence test: complete optional representative lists, same physical rep reused
lists=[{0,1},{0,2},{0,3},{1,4},{2,4},{3,4}]
D=max(sum(x in a for a in lists) for x in set.union(*lists))
count=0
for k in range(1,7):
  for keys in combinations(range(6),k):
    for reps in product(*(lists[i] for i in keys)):
      q=len(set(reps))
      assert q*D>=k
      count+=1
# Gaussian determinant bound with shared correlations (diagnostic).
for d in range(1,17):
  C=np.eye(d)+np.ones((d,d))/d
  a=1/16
  exact=np.linalg.det(np.eye(d)-2*a*C)**(-.5)
  assert exact<=np.exp(d/4)
print("PASS: exact fixed-field likelihood weights, %s shared-representative cases; 16 correlated Gaussian mgf diagnostics"%count)
