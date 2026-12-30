"""Finite exact discrete analog of the local Fourier kernel algebra.
Not evidence of continuum Fourier convergence, support estimates or physical dynamics.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

# Independent fixed-label arbitrary multilinear source on two-point factors.
def indices(k):return list(product(range(2),repeat=k))
def table(k):return {x:Q(sum((j+1)*(x[j]+1) for j in range(k))+1,1+sum(x)) for x in indices(k)}
def W(B,fs):return sum((B[x]*prod(fs[j][xj] for j,xj in enumerate(x)) for x in B),Q(0))
def product_test(fs):return {x:prod(fs[j][xj] for j,xj in enumerate(x)) for x in indices(len(fs))}
def K(B,P):return sum((B[x]*P[x] for x in B),Q(0))
# Exact Walsh transform basis mode signs; factor 2^{-k} crucial.
def phi(n):return (Q(1),Q((-1)**n))
def ft(P,n,normalize=True):return sum((P[x]*prod(phi(nj)[xj] for nj,xj in zip(n,x)) for x in P),Q(0))/(2**len(n) if normalize else 1)
def FourierK(B,P,normalize=True):return sum((ft(P,n,normalize)*W(B,[phi(nj) for nj in n]) for n in B),Q(0))
checks=0
for k in range(5):
 B=table(k)
 for fs in product(((Q(1),Q(3)),(Q(-2),Q(0)),(Q(5),Q(-1))),repeat=k):
  P=product_test(fs)
  assert FourierK(B,P)==W(B,fs)==K(B,P)
  for n in indices(k):assert ft(P,n)==prod(ft({(0,):fs[j][0],(1,):fs[j][1]},(n[j],)) for j in range(k))
  checks+=1
 # Arbitrary joint test and distinct product-sum representations.
 P={x:Q(sum((j+1)*x[j] for j in range(k))**2+1,3) for x in B}
 assert FourierK(B,P)==K(B,P)
 assert sum((P[x]*B[x] for x in B),Q(0))==K(B,P)
 if k:
  assert FourierK(B,P,False)!=K(B,P) # wrong coefficient normalization
  # Different label profile/position swaps cannot be silently identified.
  if k>=2:
   fs=[(Q(1),Q(0)),(Q(0),Q(1))]+[(Q(1),Q(1))]*(k-2)
   assert W(B,fs)!=W(B,[fs[1],fs[0],*fs[2:]])
 # No product support cutoff can leave one axis unrestricted.
 if k:
  P=product_test([(Q(1),Q(1))]*k)
  crop={x:P[x]*prod(x) for x in P}
  assert all(v==0 for x,v in crop.items() if 0 in x)
  bad={x:P[x]*prod(x[1:]) for x in P}
  assert bad!=crop
print(f'PASS: {checks} exact multilinear/product-Fourier agreement and arbitrary-joint basis checks.')
print('KILLED: incorrect mode normalization, swapped physical slots, omitted one coordinate cutoff.')
