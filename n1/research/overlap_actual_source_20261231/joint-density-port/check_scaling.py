"""Exact rational checks for scaled physical flattening and support weights.
The Fourier convergence and density themselves are proved by Lean, not numerics.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

checks=0
for k in range(0,9):
 for B in (Q(0),Q(1,13),Q(1),Q(9,2),Q(100),Q(-1)):
  s=1/(4*(abs(B)+1))
  # For empty support a bounding B may be negative; otherwise coordinates |x|<=|B|.
  x=[[abs(B)*Q((j+mu)%5-2,2) for mu in range(4)] for j in range(k)]
  # Mathlib finProdFinEquiv orders pair (mu,j) by mu*k+j.
  y=[s*x[j][mu] for mu,j in product(range(4),range(k))]
  assert all(abs(z)<Q(1,4) for z in y)
  for j in range(k):
   assert [y[mu*k+j] for mu in range(4)]==[s*x[j][mu] for mu in range(4)]
   assert [y[mu*k+j]/s for mu in range(4)]==x[j]
  assert prod(1+z for z in y)==prod(prod(1+s*z for z in row) for row in x)
  checks+=1
# Mutations: wrong flattening order (contiguous position instead of prior (mu,j)).
x=[[Q(1),Q(2),Q(3),Q(4)],[Q(5),Q(6),Q(7),Q(8)]]
y=[v for row in x for v in row]
assert [y[mu*2] for mu in range(4)]!=x[0]
# No scale: large compact projection cannot fit the middle half of a unit cell.
assert abs(Q(3))>Q(1,4)
# Uniform derivative bound must be divided by a uniform upper weight.
B=Q(12); W=max(Q(1),B); r=7; eps=Q(1,10)
eta=eps/(2*W**r)
assert B**r*eta<=eps/2 and B**r*(eps/2)>eps
print(f'PASS: {checks} exact common-scale, coordinate/block, inverse and finite-product checks.')
print('KILLED: shuffle flattened order; omit common scaling; omit Schwartz weight compensation.')
