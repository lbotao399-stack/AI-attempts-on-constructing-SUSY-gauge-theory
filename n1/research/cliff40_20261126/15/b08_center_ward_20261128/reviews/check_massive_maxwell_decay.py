"""Rational checks of the defect-adapted Wilson time weights and both spin costs."""

from fractions import Fraction as F
from itertools import product
from math import prod

m = F(1, 2592)
beta = 8192
# Both coefficients are strictly below 12 G4(0) by the first nonconstant return.
# Jensen applied to 1/x alone gives the strict lower coefficient 3/2.
b, threshold = F(7, 5), F(3, 2)
fast = 1+m+b/beta
slow = 1+m-1/F(beta)
assert 1 < slow < 1+m < fast
alpha = F(1, 30)
assert (1-alpha)*threshold-b > 0

edges = 0
pairs = 0
for marked in product((False, True), repeat=6):
    n = len(marked)
    factors = [slow if marked[t] or marked[(t+1)%n] else fast for t in range(n)]
    n_bad = sum(marked)
    assert sum(x == slow for x in factors) <= 2 * n_bad
    for t in range(n):
        loss = (factors[t] + factors[t-1])/2-1
        available = m + (0 if marked[t] else threshold/beta)
        assert available - loss >= min(threshold-b, 1)/beta
        for factor in (factors[t], 1, 1/factors[t]):
            for spin_factor in (factor, 1/factor):
                assert abs(spin_factor-1) <= factors[t]-1
                edges += 1
        for length in range(n//2+1):
            direct = prod(factors[(t+j)%n] for j in range(length))
            other = prod(factors[(t+j)%n] for j in range(length, n))
            expected = fast**length*(slow/fast)**(2*n_bad)
            assert min(direct, other) >= expected
            pairs += 1

# Rational nonflat SU(2) adjoint permutation-spin bond; use two fixed complex test vectors.
rot = (1, 2, 0)
u = ((1, 2), (4, -2), (3, 1))
v = tuple(((0, 3), (-2, 1), (2, 1))[i] for i in rot)
square = lambda x: sum(a*a + b*b for a, b in x)
inner = sum(a*c + b*d for (a,b), (c,d) in zip(u,v))
for base in (slow, fast):
    for factor in (base, 1/base, F(1)):
        delta = factor-1
        sign = (delta > 0)-(delta < 0)
        diff = [(a-sign*c, b-sign*d) for (a,b), (c,d) in zip(u,v)]
        assert ((base-1)*(square(u)+square(v))/2-delta*inner
                == (abs(delta)*square(diff)+(base-1-abs(delta))*(square(u)+square(v)))/2)
        assert base-1 >= abs(delta)

print(f"Passed {edges} local Wilson tilt inequalities, {pairs} weighted torus distances,")
print("the critical two-spin convex combination and 6 exact transported form decompositions.")

b, threshold = F(5, 2), F(51, 20)
assert (F(3, 2)+20*F(26057112,10**7))/21 > threshold
amax = 1+F(1,2000)
assert 1/amax-288*(amax-1)**2 > F(199, 200)
assert 1-288*(amax-1/amax) > F(7, 10)
assert F(99,100)*threshold-b > 0 and (8+b)/2-b > 0
assert F(199,200)-F(99,100) == F(1,200)
beta = 10**6
a = 1+m+b/beta
slow = 1+m-8/F(beta)
assert 1 < slow < a < amax
for c, last in product((slow, 1/slow, a, 1/a, F(1)), repeat=2):
    diagonal = a-c
    averaged = a-(c+last)/2
    assert 0 <= diagonal <= a-1/a
    assert diagonal**2 <= 2*(a-1/a)*averaged
    assert abs(1-c) <= a-1
for bad in (False, True):
    budget = (8+b)/2 if bad else F(99,100)*threshold
    assert (budget-b)/beta > 144*b*b / beta**2
print("The penalty-10 Maxwell coefficient, 25 hard-spin bounds, and both 5/2 tilt margins passed.")
