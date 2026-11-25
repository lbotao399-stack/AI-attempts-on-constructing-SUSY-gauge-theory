"""Exact stride-3 overlap graph and illustrative conditional tail costs."""
from collections import Counter
from itertools import product
from math import log10

P = set(product(range(9), repeat=4))
X = P | {x[:j]+(y,)+x[j+1:] for x in P for j in range(4)
         for y in (-1,9) if x[j]==(0 if y==-1 else 8)}
assert len(X)==12393

def check(X, expected, chromatic_bound):
    shifts=range(-3,4)
    actual=set()
    for d in product(shifts, repeat=4):
        shift=tuple(3*i for i in d)
        seen=any(tuple(a-b for a,b in zip(x,shift)) in X for x in X)
        if seen:
            actual.add(d)
    assert actual==expected
    assert all(any(i%chromatic_bound for i in d) for d in actual if any(d))
    deg=len(actual)-1
    print("sites",len(X),"degree",deg,"classes",chromatic_bound**4,
          "overlap categories", sorted(Counter(sum(abs(i)==3 for i in d) for d in actual).items()))
    print("log10(p) threshold upper A=0:",-chromatic_bound**4*log10(4*deg))

check(P,set(product(range(-2,3),repeat=4)),3)
check(X,{d for d in product(range(-3,4),repeat=4) if sum(abs(i)==3 for i in d)<=2},4)
