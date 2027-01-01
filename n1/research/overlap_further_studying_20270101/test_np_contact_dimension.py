"""Power and Taylor-jet checks for the completed contact estimate."""
from fractions import Fraction as F
from itertools import product
from math import comb

count = 0
for ratio, levels, w in product((3, 5), range(1, 8), range(15)):
    m = ratio**levels
    for s in range(levels):
        h = ratio**s
        # Periodized one-dimensional translated jet support, then power four.
        size = min(3, m)
        one = sum((offset % (m//h)) < size for offset in range(m)) if size <= m//h else None
        assert one == size*h
        for k in range(w+1):
            before = F(m)**(4-w)*F(h)**(w-4)*F(m, h)**k * F(one, m)**4
            assert before == size**4*F(h, m)**(w-k)
            assert before <= size**4
            count += 1

# Profile derivative on a diagonal of f(x)g(x+y). Extract Taylor coefficients
# when a proper block is collapsed before the normal jet of the whole list.
for a, b, c in product(range(8), repeat=3):
    for k in range(a+b+c+1):
        direct = comb(a+b+c, k)
        nested = sum(comb(a, i)*comb(b, j)*comb(c, k-i-j)
                     for i in range(k+1) for j in range(k-i+1))
        assert direct == nested

for p, order, twice_d in product(range(1, 9), range(11), range(3, 44)):
    d = F(twice_d, 2)
    bound = d-4*(p-1)-order
    assert 4-order+d-4*p-bound == 0
    for sub in range(1, p+1):
        outer = p-sub+1
        assert d-4*(sub-1)-order-4*(outer-1) == bound
print("Completed contacts:", count, "offset and degree checks, Taylor and nested jets")
