#!/usr/bin/env python3
"""Exact proper signed-permutation character multiplicity for a current map.
Checks finite representation theory only; no interacting RG or domain estimate.
"""
from itertools import permutations, product
from collections import Counter

terms = Counter()
for p in permutations(range(4)):
    detp = (-1)**sum(p[i] > p[j] for i in range(4) for j in range(i+1,4))
    for e in product((-1,1), repeat=4):
        if detp * e[0]*e[1]*e[2]*e[3] != 1:
            continue
        v = sum(e[i] for i in range(4) if p[i] == i)
        v2 = sum(e[i]*e[p[i]] for i in range(4) if p[p[i]] == i)
        assert (v*v-v2) % 2 == 0
        terms[v*v*(v*v-v2)//2] += 1
assert terms == Counter({0: 166, 8: 24, 96: 2})
assert sum(terms.values()) == 192
assert sum(k*n for k,n in terms.items()) == 384
print("PASS: 192 proper signed permutations, Hom multiplicity 2")
