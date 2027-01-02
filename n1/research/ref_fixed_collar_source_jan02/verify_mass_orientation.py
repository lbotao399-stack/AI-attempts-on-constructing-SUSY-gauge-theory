"""Exact finite checks of the matched-pair Pfaffian combinatorics.

No claim to prove the universal combinatorial theorem by enumeration.
Test actual old/literal charge convention and full local component order.
"""
from itertools import product, permutations
from math import factorial, prod

def sgn(seq):
    return (-1)**sum(x>y for i,x in enumerate(seq) for y in seq[i+1:])

def paired_matrix(weights):
    n=2*len(weights)
    A=[[0]*n for _ in range(n)]
    for j,w in enumerate(weights):
        A[2*j][2*j+1]=w
        A[2*j+1][2*j]=-w
    return A

def term(A, perm):
    return sgn(perm)*prod(A[perm[j]][perm[j+1]] for j in range(0,len(perm),2))

checked=0
for p in range(7):
    weights=[(-1)**j*(j+1) for j in range(p)]
    A=paired_matrix(weights)
    nonzero=set()
    for sigma in permutations(range(p)):
        for flips in product((0,1),repeat=p):
            q=tuple(k for j,b in zip(sigma,flips) for k in (2*j+b,2*j+1-b))
            assert q not in nonzero
            nonzero.add(q)
            assert term(A,q)==prod(weights)
            checked+=1
    assert len(nonzero)==2**p*factorial(p)
    if p<=4:
        signed_sum=0
        for q in permutations(range(2*p)):
            v=term(A,q)
            assert bool(v)==(q in nonzero)
            signed_sum+=v
            checked+=1
        assert signed_sum==2**p*factorial(p)*prod(weights)

# Actual local order: spin then three colors; pairSlot order: spin-pair
# then color, then slot inside each pair.
pair_order=[(2*(a//3)+b)*3+a%3 for a in range(6) for b in range(2)]
assert pair_order==[0,3,1,4,2,5,6,9,7,10,8,11]
assert sgn(pair_order)==1
J=[[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]]
gamma=[1,1,-1,-1]
old=[[(-J[i//3][j//3]*gamma[j//3]) if i%3==j%3 else 0
      for j in range(12)] for i in range(12)]
new=[[-v for v in row] for row in old]
weights=[-1]*3+[1]*3
assert [[old[i][j] for j in pair_order] for i in pair_order]==paired_matrix(weights)
assert [[new[i][j] for j in pair_order] for i in pair_order]==paired_matrix([-w for w in weights])
assert prod(weights)==prod(-w for w in weights)==-1
for n in range(2,100,2):
    assert (-1)**(n**4)==1
    assert (-1)**(6*n**4)==1
print("PASS",checked,"exact Pf summands including full enumerations through four pairs;")
print("actual 12-slot old/literal blocks and every tested even N phase agree")
