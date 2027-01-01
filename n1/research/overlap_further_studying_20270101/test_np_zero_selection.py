"""Rational controls of the physical volume recursion, with varying shifts."""
from fractions import Fraction as Q
from random import Random

r = Random(301)
checks = 0
for b in (2, 4, 6, 8):
    # alpha = 1/2.  One majorant for each residue, all shifted depths.
    factor = Q(1, 3**(4*b))
    ratio = factor*3**(b//2)
    assert 0 < ratio < 1
    for residue in range(b):
        initial = 1 + residue
        bound = max(initial, ratio/(1-ratio))
        scaled = Q(initial)
        for j in range(40):
            i = residue+(j+1)*b
            assert 3**i*3**(2*j) == 3**(i-b)*3**(2*j+b)
            assert (3**(i-b))**4*3**(4*b) == (3**i)**4
            scaled = ratio*(scaled+1)
            assert scaled <= bound
            checks += 1
    assert factor*3**(4*b) == 1  # at alpha=4 the contraction disappears

# Check the direction of the displacement and need for the larger interval.
for trial in range(200):
    k = [Q(398+r.randrange(3), 399) for _ in range(48)]
    e = [Q(r.randrange(-12, 13), 15) for _ in k]
    y = [Q(200)]
    for a, f in zip(k, e):
        y.append(y[-1]+4*a*f)
    shift = r.randint(1, 8)
    neg = sum(max(-f, 0) for f in e)
    for j in range(8, len(y)):
        assert y[j-shift] <= y[j]+4*max(k)*neg
        checks += 1
    size = max(y[8:])
    assert 4*min(k)*sum(map(abs, e[8:])) <= size + 8*max(k)*neg
# A fall outside I' would be missed if one estimated only the negative part on I'.
u = [1, 0, 0, 0]
assert u[0] > u[1] + sum(max(0, a-b) for a, b in zip(u[1:], u[2:]))
print(f"Zero selection: {checks} matched periods and signed integral checks")
