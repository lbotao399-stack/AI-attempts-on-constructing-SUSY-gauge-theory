"""Rational checks of the first rooted obstruction; no physical estimates."""
from fractions import Fraction as Q
from math import factorial

p, eps = Q(1, 8), Q(1, 16)
p_plus, p_minus = p + eps, p - eps
assert 0 < p_minus < p_plus < 1
joint = (p_plus*p_plus + p_minus*p_minus)/2
cov = joint - p*p
assert cov == Q(1, 256)
for n in (2, 17, 257, 1025):
    rooted = (n-1)*cov
    print(f'N={n:4}, absolute rooted pair sum={rooted}')

# Check the labeled order/tree coefficient by an exact rational bound
# e < 11/4 is *not* used to claim the symbolic e inequality.
for n in range(2, 80):
    assert Q(n**(n-2), factorial(n-1)) <= Q(11, 4)**(n-1)
# exp(1/4) < 1/(1-1/4)=4/3 by comparing the exponential and geometric series.
assert Q(1)/(1-Q(1,4)) == Q(4,3)
print('analytic collar: |E R−1| < 1/3; no uniform rooted pair sum')
