from itertools import product
from fractions import Fraction
from collections import Counter
# Actual constructor abstraction: finite site indices, two ordered labels,
# including two distinct zero-length labels. Series keeps n independently
# of summed lifts; child cost is nonnegative. The finite enumerator is
# checked against a larger brute producer; zero-only repeated words would
# be infinite without an n budget.
leaf=((0,0),(0,1),(1,0),(2,0))
def powkeys(n,K):
    if n==0:return [()]
    return [(p,)+s for p in leaf if p[0]<=K
            for s in powkeys(n-1,K-p[0])]
def keep(K):
    return {(n,w) for n in range(K+1) for w in powkeys(n,K-n)}
checks=0
for K in range(6):
    a=keep(K)
    b={(n,w) for n in range(K+3) for w in product(leaf,repeat=n)
       if n+sum(p[0] for p in w)<=K}
    assert a==b
    assert len(a)==sum(1 for n in range(K+1) for w in powkeys(n,K-n))
    # Distinct zero keys remain distinct, including empty power.
    assert sum(1 for n,w in a if all(p[0]==0 for p in w))==2**(K+1)-1
    checks+=3+len(a)
# Two nested actual series: outer n and each inner n_i are retained.
def nested(K):
    out=set()
    for n in range(K+1):
        for sub in product(range(K+1),repeat=n):
            if n+sum(sub)<=K:
                out.add((n,sub))
    return out
for K in range(6):
    q=nested(K)
    assert len(q)==2**K
    assert (0,()) in q
    checks+=len(q)
# Exact rational zero-physical-cost tail: original e^eps=3/2 tilt with
# q=1/4. Sum n>K is q^(K+1)/(1-q). Tilt bound uses (2/3)^(K+1).
for K in range(41):
    q=Fraction(1,4);w=Fraction(3,2)
    assert q**(K+1)/(1-q)<=w**(-(K+1))/(1-q*w)
    checks+=1
print(f'PASS {checks} structural nested-key and exact zero-length tail checks')
