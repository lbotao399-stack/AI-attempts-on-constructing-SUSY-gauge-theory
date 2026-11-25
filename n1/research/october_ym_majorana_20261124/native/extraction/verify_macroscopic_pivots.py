"""Exact incidence and noncommuting Haar-coordinate identities for the rectangle proof."""
from itertools import product


def mul(q, p):
    a, b, c, d = q
    e, f, g, h = p
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def inv(q):
    return (q[0], -q[1], -q[2], -q[3])


units = [tuple(sign * int(i == j) for i in range(4)) for j, sign in product(range(4), (-1, 1))]
for left, pivot, right, new_x in product(units, repeat=4):
    old_x = mul(left, inv(pivot))
    other = mul(pivot, inv(right))
    fixed = mul(old_x, other)
    new_pivot = mul(inv(new_x), left)
    assert mul(inv(mul(inv(new_x), fixed)), new_pivot) == right
print("4096 noncommuting three-link pivot replacements verified")

trials = 0
for N in (6, 9, 12, 27):
    for b1, b2 in product(range(1, N // 2 + 1), repeat=2):
        pivots = {(t, h) for t in range(1, N - b2, 2) for h in range(N - b1)}
        assert len(pivots) >= N * N / 16
        pairs = [(t + q, h) for t, h in pivots for q in (-1, 0)]
        assert len(pairs) == len(set(pairs))
        for t, h in pivots:
            horizontal = [(height, h + r) for height in (t, t + b2) for r in range(b1)]
            assert horizontal.count((t, h)) == 1
            assert all(p >= (t, h) for p in set(horizontal).intersection(pivots))
        trials += 1
print(f"{trials} periodic rectangle geometries verified")
