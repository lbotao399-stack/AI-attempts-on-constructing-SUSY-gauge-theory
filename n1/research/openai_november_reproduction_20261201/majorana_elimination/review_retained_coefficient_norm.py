"""Exact coefficient identity for full-rank and singular six-mode skew forms."""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def pf(k, slots):
    if not slots:
        return 1
    return sum((-1)**(j+1)*k[slots[0]][slots[j]]*
               pf(k, slots[1:j]+slots[j+1:]) for j in range(1,len(slots)))


v = [1,2,3,-1,2,-2]
q = [[F(i==j) - F(2*v[i]*v[j], sum(z*z for z in v)) for j in range(6)]
     for i in range(6)]

for paired in [(2,3,5),(2,3,0),(0,0,0)]:
    k = [[sum(s*(q[2*g][i]*q[2*g+1][j]-q[2*g+1][i]*q[2*g][j])
              for g,s in enumerate(paired)) for j in range(6)] for i in range(6)]
    totals=[]
    for j in range(4):
        coeff=[pf(k,I) for I in combinations(range(6),2*j)]
        squared=sum(x*x for x in coeff)
        assert squared==sum(prod(s*s for s in J) for J in combinations(paired,j))
        assert sum(abs(x) for x in coeff)**2<=len(coeff)*squared
        totals.append(squared)
    assert sum(totals)==prod(1+s*s for s in paired)
    print(paired, [int(x) for x in totals])
assert F(20)+F(1,2592)<F(68,25)**3
assert (1+F(68,25)**2)**3 < F(49,2)**2
