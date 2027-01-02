"""Exact finite grouped-support metadata and cancellation norm diagnostic."""
from itertools import product
from fractions import Fraction
from collections import defaultdict
N=0
supports=[frozenset({0}),frozenset({1}),frozenset({0,1}),frozenset({1,2})]
Q=[(X,o,D) for X in supports for o in X for D in (frozenset(),X)]
for rows in product(Q,repeat=3):
  groups=defaultdict(list)
  for j,(X,o,D) in enumerate(rows):
    tag=j%2
    label=('K',tag,X,D,o) if D else ('E',tag,X,o)
    groups[label].append((X,o,D))
  for label,items in groups.items():
    X=frozenset().union(*(x for x,_,_ in items))
    assert X==label[2]
    assert all(x==X and o==label[-1] and o in X for x,o,D in items)
    if label[0]=='K':assert all(D==label[3] and D and D<=X for _,_,D in items)
    else:assert all(not D for _,_,D in items)
    N+=1
# Sharp grouped norm need not control sum of positive pre-cancellation prices:
assert abs(Fraction(17)+Fraction(-17))==0
assert abs(Fraction(17))+abs(Fraction(-17))==34
print(f'PASS: {N} intrinsic grouped support/root/flag cases; exact cancellation counterexample')
