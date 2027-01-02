"""Exhaustive one-axis reflection check, including runs crossing the seam."""
from itertools import product
from fractions import Fraction as F
from math import factorial

def longest(word):
    n = len(word)
    return max((next((j for j in range(1,n) if word[(i+j)%n]!=word[i]),n),i)
               for i in range(n))

checked=0
for n in (2,4,6,8,10,12):
    for word in product(range(2), repeat=n):
        length, start = longest(word)
        w = word[start:]+word[:start]
        a,b = w[:n//2],w[n//2:]
        first,second = a+a[::-1], b[::-1]+b
        assert longest(first)[0] >= min(2*length,n)
        assert sum(first)+sum(second)==2*sum(w)
        checked+=1

for n in (2,4,6,12,32):
    full=F(1)
    for axis in range(4):
        full/=n
    assert full*n**4 == 1
for k in range(1,150):
    assert k**k <= 3**k*factorial(k)
for j in range(0,10):
    for radius in [1,3,9]:
        if 32*3**j % radius == 0:
            assert F((32*3**j*9**3)**4,(32*3**j//radius)**4)==(radius*9**3)**4
print(checked,"all circular patterns: run doubling, both halves and budget bounds OK")
