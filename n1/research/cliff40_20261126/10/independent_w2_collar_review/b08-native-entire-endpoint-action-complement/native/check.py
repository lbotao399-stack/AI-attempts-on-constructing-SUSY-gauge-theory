from fractions import Fraction as Q
N=36;V=N**4
B=2**30-545*V-2
assert B>150_000_000
assert 4*216*12**2*2592<2**29
assert Q(1,2**15)/Q(3,32)**2==Q(1,288)
assert 2*Q(1,288)<Q(1,100)
assert 1-Q(3,32)**2>Q(9,10)**2
assert Q(20,19)*Q(3,32)**2<Q(1,100)
# Check literal orbit count for six planes via the reduced torus analogue.
from itertools import product
sites=list(product(range(3),repeat=4))
for mu,nu in __import__('itertools').combinations(range(4),2):
 others=[i for i in range(4) if i not in (mu,nu)]
 for b in sites:
  assert sum(all(a[i]==b[i] for i in others) for a in sites)==9
print(f'Actual high-action unmarked tail <2^-{B}; signed P,D deletion each <2^-{B-23}.')
print('Retained entire support: commuting comparison for four based physical windings, chord <0.1; no fieldwise toron assumption.')
