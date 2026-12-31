"""Exact finite regression controls for distinct-address typed connected-set bound.
Not a test of the physical chart or an all-volume bound.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial

def connected(sets):
    reached={0}
    while True:
        more={j for j,s in enumerate(sets) if any(s & sets[i] for i in reached)}
        if more <= reached: return len(reached)==len(sets)
        reached|=more

def evaluate(supports, kinds, weights, x):
    # Finite support-size surrogate c=|X| with C=1 and exp reserve >= 2^c.
    # δ=1/2, exp(δ c)<=2^c. Stronger price b=2^c w.
    budgets=[max(sum(w*2**len(s) for s,t,w in zip(supports,kinds,weights)
                    if t==typ and y in s) for y in range(3)) for typ in range(3)]
    gam,a,b=budgets
    K=Q(8); q=K*gam
    assert q<1
    for m in range(kinds.count(0)+1):
        total=Q(0)
        for ids in combinations(range(len(supports)),m+2):
            if [kinds[i] for i in ids].count(1)!=1 or [kinds[i] for i in ids].count(2)!=1: continue
            ss=[supports[i] for i in ids]
            if not any(x in z for z in ss) or not connected(ss):continue
            w=Q(1)
            for i in ids:w*=weights[i]
            total+=w
        upper=Q((m+2)*(m+1))*K**(m+1)*gam**m*a*b
        assert total<=upper
    return 1

pool=[frozenset(s) for k in range(1,4) for s in combinations(range(3),k)]
count=0
for ss in product(pool,repeat=4):
    for x in range(3):
        count+=evaluate(ss,[0,0,1,2],[Q(1,1000),Q(1,1500),Q(2,100),Q(3,100)],x)
for m in range(100):
    assert (m+2)*(m+1)==2*comb(m+2,2)
for m in range(10):
    for n in range(10):
        U=set(range(m)); V=set(range(n))
        assert 2*len(U|V)>=len(U)+len(V)
# A scalar bound for F(u,v) on the positive quadrant does not imply a coefficient
# bound: 2uv <= u²+v², but RHS has zero uv coefficient.
assert 2*Q(2)*Q(3) <= Q(2)**2+Q(3)**2
print(f"PASS: {count} finite typed-support tests; ordered placements and shared alarm union controls")
