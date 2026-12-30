"""Exact checks for the three side-20 matchings. No floating point operations.

The universal inequalities and continuum of offsets are treated algebraically
in holonomy_review.md. This checker tests finite signs, factors and constants.
"""
from fractions import Fraction as F
from itertools import combinations, product

# Real Euclidean Clifford algebra, exterior monomials ordered by axis.
def multiply(x, y):
    result = {}
    for m, a in x.items():
        for n, b in y.items():
            inversions = sum(i > j for i in m for j in n)
            word = tuple(sorted(set(m) ^ set(n)))
            result[word] = result.get(word, 0) + a*b*(-1)**inversions
    return {m: a for m, a in result.items() if a}

def scale(r, x):
    return {m: r*a for m, a in x.items()}

def adj(x):
    return {m: a*(-1)**(len(m)*(len(m)-1)//2) for m, a in x.items()}

unit = {(): 1}
gamma = [{(k,): 1} for k in range(4)]
grade = {(0,1,2,3): 1}
def numerator(j):
    return {(0,1): 1, (0,j): -1}

# Six source label bits ordered lexicographically. Filter to perfect matchings.
edges = list(combinations(range(4),2))
found = []
for bits in product((0,1),repeat=6):
    a,b,c,d,e,f = bits
    signs = [a, b if a*f else -b, -c if a*f != b*e else c, d,e,f]
    pairs = [(i,j,s) for (i,j),s in zip(edges,signs) if s]
    axes = [k for i,j,_ in pairs for k in (i,j)]
    if sorted(axes) != [0,1,2,3]:
        continue
    found.append(pairs)
    assert signs[0]*f-signs[1]*e+signs[2]*d == 1
    # Omit square roots. d2 is the squared denominator of the intertwiner.
    M,d2 = {1:(unit,1),2:(numerator(2),2),
            3:(multiply(numerator(2),numerator(3)),4)}[axes[1]]
    target = [term for i,j,s in pairs for term in (scale(s,gamma[i]),gamma[j])]
    for src,dst in zip([unit,grade]+gamma,[unit,grade]+target):
        assert multiply(multiply(M,src),adj(M)) == scale(d2,dst)
assert len(found) == 3
print("Signed matchings, grading and four spin intertwiners checked for",found)

# All exponents are modulo 400 in q = exp(-i*pi/200).
# The seed's y support is a single residue. Check all x on that support.
# For V w_n = w_(n+1), use the output support of w_(n+1).
for s in (-1,1):
    def w(n,x,y):
        assert (y+n-10)%20 == 0
        return s*(n*x+200*((y+n)//20))
    for n,x in product(range(400),range(20)):
        y = (10-n)%20
        u = (200-20*s*y)*(x==19) + w(n,(x+1)%20,y)
        assert (u-s*n-w(n,x,y))%400 == 0
        y = (10-n-1)%20
        v = s*x + 200*(y==19) + w(n,x,(y+1)%20)
        assert (v-w((n+1)%400,x,y))%400 == 0
print("Both signed AP plane changes of basis checked")

# C=U^a V^b, C e_n=q^{a(n+b)}e_{n+b}. Check CU=q^{-b}UC
# and CV=q^a VC on each residue. The other parameter cancels identically.
for n,k in product(range(400),repeat=2):
    assert (n-((-k)+(n+k)%400))%400 == 0
    assert (k*((n+1)%400)-k*n-k)%400 == 0
# With eta=1/10 the Young term is 9 * 4 / 2 * (pi/400)^2.
assert 18*(F(22,7)/400)**2 < F(12,10000)
slope = F(9,10)
floor = slope*F(156,10000)-F(12,10000)
extra = slope*F(15,1000)
assert floor == F(1284,100000) and floor+extra == F(2634,100000)
# Weighted bound is decreasing in p for p<=1 and increasing for p>=1.
assert F(1972,1000)*extra > F(14,1000) > 0
bottom = -F(34,1000)+F(14,1000)+F(1972,1000)*floor
assert bottom == F(532048,10**8)
assert bottom/64 > F(8,10**5)
assert F(1,10000)/(4*F(63,64)) < F(8,10**5)
print("Uniform weighted floor",bottom,"and energy floor",bottom/64)
