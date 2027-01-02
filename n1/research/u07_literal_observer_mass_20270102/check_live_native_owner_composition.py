"""Exact rational checks of the selected affine and aggregate energy seam."""
from fractions import Fraction as Q
import random
R = random.Random(20270102)
for _ in range(1000):
    n = R.randrange(1, 50)
    owner = [R.choice([False, True]) for _ in range(n)]
    selected = [R.choice([False, True]) for _ in range(n)]
    original = [Q(R.randrange(-50, 51), R.randrange(1, 10)) for _ in range(n)]
    extension = [original[i] if selected[i] else Q(R.randrange(-100, 101))
                 for i in range(n)]
    def neg(v):
        return -sum((v[i]**2/2 for i in range(n) if owner[i] and selected[i]), Q(0))
    assert neg(original) == neg(extension)
    c0, t, size = Q(R.randrange(0, 100), 11), Q(R.randrange(100), 17), R.randrange(100)
    E = c0*t*t*size
    loss = E/4
    assert E-loss >= c0*t*t*size/2
print("PASS: 1000 exact selected-affine and reduced-reserve checks; not a physical source proof")
