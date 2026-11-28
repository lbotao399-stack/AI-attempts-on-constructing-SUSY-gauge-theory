from fractions import Fraction as F
from itertools import combinations,product
def chars(K):
 n=len(K)
 return [{i for i in range(n) if x>>i&1} for x in range(1<<n)]
def ck(K):
 n=len(K); S=set(range(n)); subsets=chars(K)
 t=[(x-1)/(x+1) for x in K]
 pm=lambda J: __import__('math').prod(t[i] for i in J)
 r=lambda I:(pm(I)+pm(S-I))/(1+pm(S))
 states=[s for s in product([1,-1], repeat=n) if __import__('math').prod(s)==1]
 prod_=__import__('math').prod
 weights=[prod_(K[i] for i in S if s[i]==1) for s in states]
 Z=sum(weights)
 for I in subsets:
  assert r(I)==sum(w*prod_(s[i] for i in I) for s,w in zip(states,weights))/Z
  if all(x>=1 for x in K):
   assert (1-r(I))/2<=sum(F(1,K[i]*K[j]) for i in I for j in S-I)
  for J in subsets:
   a,b,c,d=map(pm,(I&J,I-J,J-I,S-(I|J)))
   cov=r(I^J)-r(I)*r(J)
   assert cov==(b*c*(1-a*a)*(1-d*d)+a*d*(1-b*b)*(1-c*c))/(1+a*b*c*d)**2
   if all(x>=1 for x in K):
    assert cov >= 0
ck(list(map(F,[2,3,5,7,11])))
ck([F(1,3),F(2),F(4),F(1,9),F(11)])
rho=F(1,311040); N=36
assert 1-rho*rho/2>F(3,4) and 12*N**3==559872
print('PASS exact 2x1024 parity covariances, 32 positive-defect bounds; exponent >=559872 at N36')
