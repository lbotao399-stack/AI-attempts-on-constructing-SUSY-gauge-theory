"""Physical chain error, reversed shell estimate and scaling gates."""
from fractions import Fraction as F
from itertools import product


def cut(w2, parity):
    return max(w2, 4+parity)  # twice the zero cut


# Twice the field top and twice its weight, fixing the receiving parity.
for b, c, m in product(range(6, 22), range(6, 22), (-1, 1, 2)):
    w = b+c if m == -1 else b+c-5-2*m
    if w < 4:
        continue
    for raised in (0, 1):
        a = w+raised
        for k in range(33):
            u = cut(a-2*k, a % 2)
            exponent = 4-k-F(u, 2)-1+F(3, 200)
            assert exponent <= 3-F(a, 2)+F(1, 40)
            # Apply q to the unraised error or use an already varied input.
            undo = F(w+1, 2)-4+F(1, 40)
            assert exponent - F(1-raised, 2)+undo <= -F(9, 10)

# A two-dimensional reading with opposite constant changes of phase,
# a finite moving error on both matrix entries and a much smaller chain error.
for power, u, v, sign in product(range(2, 33), (-3, 1, 5), (-2, 2, 7), (-1, 1)):
    size = 2**power
    alpha = F(sign, power**2)
    t = F(1, power)
    err = F(sign, size**9)
    uj = u+F(sign, size)
    vj = v-F(1, size)
    gamma = (err-alpha*uj)/vj
    assert abs(gamma/alpha + F(u, v)) <= F(16, size)
    assert abs(alpha/t) == F(1, power)
    assert abs(err/alpha) < F(1, size**7)
    assert gamma != 0

# Admissible dropping inputs into the two n=4 targets and n=2 target.
# Use the ghost upper bounds of Physical §5, without computing ranks.
for (n, r), source in [((6, 2), (10, 5)), ((10, 2), (14, 5)), ((12, 4), (16, 7))]:
    possible = [(n+4*s, r-1+4*s) for s in range(1, 17)
                if r-1+4*s <= (8 if n-r == 8 else 7)]
    assert possible == [source]
    assert sum((2*source[0], source[1], 1, -2*n, -r)) == 12
print("Two scales: assigned tops, 558 shell estimates, three lowerings")
