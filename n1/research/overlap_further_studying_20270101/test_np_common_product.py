"""One real signed subtraction and the lowering commutator on a finite cut."""
from fractions import Fraction as F
from itertools import product


def mul(a, b):
    pairs = {}
    for i, x in a.items():
        for j, y in b.items():
            pairs[i+j] = pairs.get(i+j, 0)+x*y
    return pairs


for count, m in product(range(1, 8), range(1, 26)):
    # Eliminate all m-independent divergences 2^(k*n), 1<=k<=count,
    # using only the evaluations n=m+i*stride.
    stride = m+5
    weights = {m: F(1)}
    for k in range(1, count+1):
        q = 2**(k*stride)
        weights = mul(weights, {0: F(q, q-1), stride: -F(1, q-1)})
    assert sum(weights.values()) == 1
    assert min(weights) == m and sum(map(abs, weights.values())) <= 1+F(1, m)
    for k in range(1, count+1):
        assert sum(x*2**(n*k) for n, x in weights.items()) == 0
    assert abs(sum(x*F(1, 2**n) for n, x in weights.items())) <= F(2, 2**m)

# Source x, y and target h, z, u, e. d1 x=k y, d0 h=e, d1 z=v e.
# Map x -> z + (k*p-v)h, y -> p e. Check d^2 and both sides of (5).
def apply(rows, vec):
    return tuple(sum(a*b for a, b in zip(row, vec)) for row in rows)


for k, p, v in product(range(-3, 4), repeat=3):
    unit = (0, 0, 0, 0)
    d0 = (unit, unit, unit, (1, 0, 0, 0))
    d1 = (unit, unit, unit, (0, v, 0, 0))
    delta = ((0, 0), (k, 0))
    m0 = ((0, 0), (1, 0), (0, 0), (0, p))
    m1 = ((k*p-v, 0), (0, 0), (0, 0), (0, 0))
    for a in ((1, 0), (0, 1)):
        t, b = apply(m0, a), apply(m1, a)
        assert apply(d0, t) == apply(d1, b) == unit
        assert apply(delta, apply(delta, a)) == (0, 0)
        assert apply(m0, apply(delta, a)) == tuple(
            x+y for x, y in zip(apply(d0, b), apply(d1, t)))
for eta in (F(1, 160), F(1, 200), F(1, 256)):
    for excess in range(-32, 121):
        for h in range(3):
            slack = F(1, 32)
            ordinary = excess+F(h, 2)
            loss = (1+eta)*(excess-slack)+1+F(h, 2)-ordinary-slack
            assert loss > F(1, 2)
print("Common product: 175 signed prescriptions, 343 corrections, exterior powers")
