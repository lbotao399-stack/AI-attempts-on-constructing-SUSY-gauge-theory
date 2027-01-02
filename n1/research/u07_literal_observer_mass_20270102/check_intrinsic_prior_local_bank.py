from fractions import Fraction as Q
from itertools import product
from math import factorial

# A finite diagnostic of locality bookkeeping, not physical Yang-Mills.
# A remote uncovered flag is a global coverage failure but local activity
# remains unchanged. Zero-extension by global completion is invalid.
def local_leaf(u, support):
    return Q(1 + sum(u[i] for i in support), 7)
def global_zeroed(u, support):
    return local_leaf(u, support) if u[3] == 0 else Q(0)
a=(2,3,4,0); b=(2,3,4,1)
assert local_leaf(a,(0,1)) == local_leaf(b,(0,1))
assert global_zeroed(a,(0,1)) != global_zeroed(b,(0,1))

# A regular toy numbered tuple uses its actual repeated leaves; an
# inactive negative correction's changing numeric value is immaterial.
supports = ((0,), (0,1), (2,), (3,))
regular = ((0,1),(1,1),(2,3),(3,3))
def tuple_value(u, j):
    t=regular[j]
    x=Q(-1,factorial(len(t)))  # two-vertex connected example
    for i in t:
        x*=local_leaf(u,supports[i])
    return x
def restored(u, m):
    x=local_leaf(u,supports[0])
    for j,k in enumerate(m):
        x *= (-tuple_value(u,j))**k/Q(factorial(k))
    return x
n=0
for m in product(range(3),repeat=4):
    needed={0}
    for j,k in enumerate(m):
        if k:
            needed.update(i for l in regular[j] for i in supports[l])
    for u in product(range(2),repeat=4):
        w=tuple(u[i] if i in needed else 1-u[i] for i in range(4))
        assert restored(u,m)==restored(w,m),(m,needed,u,w)
        n+=1
print(f"PASS {n} exact local restored factorial/read tests; global admission counterexample")
