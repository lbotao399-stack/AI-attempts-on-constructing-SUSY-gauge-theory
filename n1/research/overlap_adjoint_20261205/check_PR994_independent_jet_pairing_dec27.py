"""Independent exact Taylor-jet pairing audit for the coefficient functional in #994 Lemma 2.
Author's homogeneous theta-transpose tests cannot detect a shared factorial omission.
This test checks the independent nonzero linear pairing, not an interacting estimate.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
from random import Random

def exponents(total, d):
 if d==1:
  yield (total,);return
 for k in range(total+1):
  for tail in exponents(total-k,d-1): yield (k,)+tail

def diff_at_origin(coeffs,beta):
 # Direct falling-factorial differentiation of every term, each variable separately.
 ret=F(0)
 for a,c in coeffs.items():
  x=c
  for k,l in zip(a,beta):
   if k!=l: x=0;break
   for m in range(l): x*=k-m
  ret+=x
 return ret

rng=Random(994)
checks=mutants=0
for d,degree in [(2,2),(3,2),(4,3),(2,4),(5,3)]:
 labels=list(exponents(degree,d))
 for seed in range(15):
  l={a:F(rng.randint(-7,7),rng.randint(1,5)) for a in labels}
  good={a:x/prod(factorial(k) for k in a) for a,x in l.items()}
  bad=dict(l) # shared missing factorial in the polynomial coefficients
  for b in labels:
   assert diff_at_origin(good,b)==l[b]
   checks+=1
  # Independently pair a random nonzero derivative distribution with the test polynomial.
  q={a:F(rng.randint(-5,5),rng.randint(1,4)) for a in labels}
  direct=sum(q[a]*l[a] for a in labels)
  assert sum(q[a]*diff_at_origin(good,a) for a in labels)==direct
  checks+=1
  if sum(q[a]*diff_at_origin(bad,a) for a in labels)!=direct: mutants+=1
assert mutants >=70
print('PASS',checks,'exact arbitrary nonzero jet/dual pairings;',mutants,'shared factorial mutants rejected')

