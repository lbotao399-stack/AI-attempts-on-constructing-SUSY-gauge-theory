"""Exact checks of shell arithmetic on the max-coordinate Z^4 lattice."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def shell(r):
    return 1 if r == 0 else 64*r**3 + 16*r


def series(z):
    return (1+76*z+230*z*z+76*z**3+z**4)/(1-z)**4


for r in range(1, 7):
    assert sum(max(map(abs, x)) == r for x in product(range(-r,r+1), repeat=4)) == shell(r)
    assert shell(r) == (2*r+1)**4-(2*r-1)**4
# Check generating function as an exact recurrence (denominator (1-z)^4).
numerator = (1,76,230,76,1)
for n in range(100):
    coef = sum((-1)**j*comb(4,j)*shell(n-j) for j in range(min(4,n)+1))
    assert coef == (numerator[n] if n < len(numerator) else 0)

z = Q(1,2)
s = series(z)
assert s == 1697
assert sum(shell(r)*z**r for r in range(80)) < s
print(f'S(log 2) = {s}')
for b in (0,1,4,5):
    t = sum(shell(r)*z**max(1,r-2*b+1) for r in range(120))
    assert sum(shell(r) for r in range(2*b+1)) == (4*b+1)**4
    m = 2*b
    zeroth = z/(1-z)
    first = z/(1-z)**2
    second = z*(1+z)/(1-z)**3
    third = z*(1+4*z+z*z)/(1-z)**4
    exact = z*((4*b+1)**4 + 64*(third+3*m*second+3*m*m*first+m**3*zeroth)
               + 16*(first+m*zeroth))
    assert 0 < exact-t < Q(1,2**80)
    print(f'B={b}; anchor-to-hit factor at exp(-epsilon)=1/2: {exact}')
assert z*series(z) == Q(1697,2)
