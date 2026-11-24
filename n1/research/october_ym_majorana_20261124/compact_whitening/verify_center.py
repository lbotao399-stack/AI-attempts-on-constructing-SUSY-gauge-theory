"""Exact finite-range, signed-gauge-frame and residual checks for the center iteration."""
from fractions import Fraction

LENGTH = 32
M = 3
ZERO = (Fraction(0),) * 3


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def scale(c, x):
    return tuple(c * a for a in x)


def rotate(i, x, undo=False):
    # Genuine SO(3) site frames, periodic in their vertex index.
    for _ in range(((-i if undo else i) % 3)):
        x = (x[2], x[0], x[1])
    return x


def hessian(v, transformed):
    if transformed:
        plain = [rotate(i, x, undo=True) for i, x in enumerate(v)]
        return [rotate(i, x) for i, x in enumerate(hessian(plain, False))]
    return [add(scale(24, x), scale(-4, add(v[i - 1], v[(i + 1) % LENGTH])))
            for i, x in enumerate(v)]


def precondition(v, transformed):
    total = list(v)
    power = list(v)
    for _ in range(1, M):
        hp = hessian(power, transformed)
        power = [add(x, scale(Fraction(-1, 32), y)) for x, y in zip(power, hp)]
        total = [add(x, y) for x, y in zip(total, power)]
    return [scale(Fraction(1, 32), x) for x in total]


def force(v, source, transformed):
    linear = hessian(v, transformed)
    # Gradient of ||v_i||^4/4 in every frame.
    return [add(f, add(h, scale(sum(a*a for a in x), x)))
            for f, h, x in zip(source, linear, v)]


def max_norm(rows):
    return max(abs(a) for x in rows for a in x)


def check():
    source = [ZERO for _ in range(LENGTH)]
    source[0] = (Fraction(1, 64), Fraction(-1, 128), Fraction(1, 256))
    other_source = [rotate(i, x) for i, x in enumerate(source)]
    v, w = list([ZERO] * LENGTH), list([ZERO] * LENGTH)
    previous = None
    for k in range(5):
        residual = force(v, source, False)
        other = force(w, other_source, True)
        assert w == [rotate(i, x) for i, x in enumerate(v)]
        assert other == [rotate(i, x) for i, x in enumerate(residual)]
        assert all(x == ZERO for i, x in enumerate(v)
                   if min(i, LENGTH-i) > k*M)
        size = max_norm(residual)
        if previous is not None:
            assert size <= previous / 4
        previous = size
        v = [add(x, scale(-1, step)) for x, step in zip(v, precondition(residual, False))]
        w = [add(x, scale(-1, step)) for x, step in zip(w, precondition(other, True))]
    print('5 complete exact center/residual arrays in 32 cells and 3 coordinates; '
          'all 4 contraction ratios at most 1/4, frame covariance and finite ranges exact.')


if __name__ == '__main__':
    check()
