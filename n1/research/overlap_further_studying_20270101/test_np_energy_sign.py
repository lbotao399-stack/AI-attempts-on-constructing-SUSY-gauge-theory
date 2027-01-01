"""Finite controls of the sign, moment replacement and powers of the mesh."""
from fractions import Fraction as F
from math import comb


# A reflected time kernel of rank two. The sign of the wrapped term
# matters even though both signs decay at fixed t as the period grows.
for n in (5, 11, 27, 81):
    q = F(7, 9)
    kernel = [q**j + q**(2*n-j) for j in range(2*n+1)]
    bad = [q**j - q**(2*n-j) for j in range(2*n+1)]
    assert kernel == kernel[::-1]
    assert all(kernel[j+1] <= kernel[j] for j in range(n))
    for i in range(1, n):
        for j in range(1, n):
            a, b, c = 2*i, 2*j, i+j
            det = lambda x: x[a]*x[b] - x[c]*x[c]
            assert det(kernel) == (q**(n+i-j)-q**(n+j-i))**2
            assert det(bad) == -det(kernel)
            if i != j:
                assert det(bad) < 0 and 2*kernel[c] < kernel[a]+kernel[b]

# Discrete counterpart of (10). Delete a small positive atom at zero
# and replace it on p existing nodes, checking signs and the first miss.
for p in (1, 2, 3, 8, 31, 128):
    scale = 2**(p+2)
    adj = [(-1)**(k+1)*comb(p, k) for k in range(1, p+1)]
    assert min(scale+a for a in adj) > 0
    moments = [sum(a*k**j for k, a in enumerate(adj, 1)) for j in range(p+1)]
    assert moments[:-1] == [1] + [0]*(p-1)
    assert moments[-1] != 0
    if p > 1:
        assert min(1+a for a in adj) <= 0

# Orders from the two spinor tests and the two quadrature errors.
order = 2*(5+1+4+4)+2
assert order == 30
assert -2 + F(order, 32) <= -1
assert 2 - F(129, 32) <= -1
assert 2 - F(95, 32) > -1
assert -2 + F(order, 16) > -1
# The transfer to a smaller cell pays the physical deficit once.
for n0 in (32, 288, 2592):
    for i in range(10):
        for j in range(15):
            side = F(1, 2*3**j)
            cells = (3**i / side)**4
            assert F((n0*3**i)**4, cells) == (n0*side)**4
print("Energy sign: spin-circle minors, moments through degree 127, both errors, 450 grids")
