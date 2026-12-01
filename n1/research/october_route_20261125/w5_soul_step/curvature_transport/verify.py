"""Exact finite checks for transport of the first Wilson block (stdlib only)."""

from functools import cache
from itertools import product

PERIOD = 3
ROOT = (0, 0, 0, 0)
SITES = tuple(product(range(PERIOD), repeat=4))
IDENTITY = (1, 2, 3)  # signed images of the three colour basis vectors
RX = (1, 3, -2)       # positive quarter-turn around x
RY = (-3, 2, 1)       # positive quarter-turn around y


def sign(n):
    return 1 if n >= 0 else -1


def compose(left, right):
    return tuple(sign(s) * left[abs(s) - 1] for s in right)


def inverse(rot):
    out = [0] * 3
    for j, s in enumerate(rot, 1):
        out[abs(s) - 1] = sign(s) * j
    return tuple(out)


def power(rot, n):
    out = IDENTITY
    for _ in range(n % 4):
        out = compose(out, rot)
    return out


def defect_squared(left, right):
    # For rotations in SO(3), ||A-B||_op^2 = 3 - trace(A^T B).
    relative = compose(inverse(left), right)
    return 3 - sum(sign(s) for j, s in enumerate(relative, 1) if abs(s) == j)


def shift(x, direction):
    axis = abs(direction) - 1
    return tuple(v + sign(direction) * (i == axis) for i, v in enumerate(x))


def add(x, r):
    return tuple(a + b for a, b in zip(x, r))


def torus(x):
    return tuple(v % PERIOD for v in x)


def frame(x):
    a, b, c, d = torus(x)
    return compose(power(RX, a + c), power(RY, b + d))


@cache
def positive_link(flat, x, mu):
    if flat:
        # Flat with nontrivial holonomy, in a nonconstant periodic frame.
        basic = power(RX, (1, 0, 1, 2)[mu])
    else:
        a, b, c, d = x
        basic = compose(power(RX, mu + a + c), power(RY, 1 + b + d))
    return compose(compose(frame(x), basic), inverse(frame(shift(x, mu + 1))))


def transport(flat, x, word):
    out = IDENTITY
    for d in word:
        y = shift(x, d)
        rot = (positive_link(flat, torus(x), d - 1) if d > 0
               else inverse(positive_link(flat, torus(y), -d - 1)))
        out = compose(out, rot)
        x = y
    return out


def path(x, y, descending=False):
    axes = range(3, -1, -1) if descending else range(4)
    return tuple(sign(y[i] - x[i]) * (i + 1)
                 for i in axes for _ in range(abs(y[i] - x[i])))


def reverse(word):
    return tuple(-a for a in reversed(word))


def seam(x, y):
    return (-1) ** ((y[0] // PERIOD - x[0] // PERIOD) % 2)


def matrix(rot):
    return tuple(sign(s) if abs(s) == i else 0 for s in rot for i in (1, 2, 3))


def left_multiply(rot, values):
    out = [0] * 9
    for col in range(3):
        for i, s in enumerate(rot):
            out[3 * col + abs(s) - 1] = sign(s) * values[3 * col + i]
    return out


def accumulate(dst, coefficient, values):
    for i, v in enumerate(values):
        dst[i] += coefficient * v


# A colour-blind spin-identity test kernel with multiple lifts at one endpoint.
# It is a finite stencil, serving as a probe of the product identity.
STENCIL = {ROOT: 3, (1, -1, 1, 0): 2, (3, 0, 0, 0): 1,
           (-3, 0, 0, 0): -2, (3, 3, 0, 0): 1, (0, 0, -3, 0): -1,
           (2, -2, 0, 1): 2, (4, -1, 1, 0): -1}


def empty_spin():
    # Independent coefficients of I, gamma_0, ..., gamma_3, each a colour matrix.
    return [[0] * 9 for _ in range(5)]


def wilson_terms(x):
    # Exact original-variable 162 L at m=0: (spin slot, coefficient).
    yield x, (), ((0, 648),)
    for d in (1, -1, 2, -2, 3, -3, 4, -4):
        yield shift(x, d), (d,), ((0, -81), (abs(d), 81 * sign(d)))
    for z in SITES:
        yield z, reverse(path(ROOT, x)) + path(ROOT, z), ((0, 2),)


def direct_product(flat, descending, y):
    # First periodize the probe with spin sign, then apply the transport
    # average Q and broadcast Q^dagger on the actual finite torus.
    probe = {}
    pinned = [0] * 9
    for z in SITES:
        local = [0] * 9
        for r, coeff in STENCIL.items():
            end = add(z, r)
            if torus(end) == y:
                rot = transport(flat, z, path(z, end, descending))
                accumulate(local, coeff * seam(z, end), matrix(rot))
        probe[z] = local
        root_transport = transport(flat, ROOT, path(ROOT, z))
        accumulate(pinned, 1, left_multiply(root_transport, local))

    result = {}
    for x in SITES:
        out = empty_spin()
        accumulate(out[0], 648, probe[x])
        root_transport = transport(flat, ROOT, path(ROOT, x))
        accumulate(out[0], 2, left_multiply(inverse(root_transport), pinned))
        for d in (1, -1, 2, -2, 3, -3, 4, -4):
            z = shift(x, d)
            term = left_multiply(transport(flat, x, (d,)), probe[torus(z)])
            accumulate(out[0], -81 * seam(x, z), term)
            accumulate(out[abs(d)], sign(d) * 81 * seam(x, z), term)
        result[x] = out
    return result


def replay(flat, descending, y, eps2):
    actual = direct_product(flat, descending, y)
    comparisons = nonzero = 0
    for x in SITES:
        reference, residual = empty_spin(), empty_spin()
        for z, word, spin in wilson_terms(x):
            for r, coeff in STENCIL.items():
                end = add(z, r)
                if torus(end) != y:
                    continue
                via = word + path(z, end, descending)
                direct = path(x, end, descending)
                p, q = transport(flat, x, via), transport(flat, x, direct)
                axes = [(-1 if descending else 1) * abs(d) for d in via]
                swaps = sum(a > b for j, a in enumerate(axes) for b in axes[j+1:])
                assert defect_squared(p, q) <= eps2 * swaps ** 2
                if flat:
                    assert p == q
                comparisons += 1
                pm, qm = matrix(p), matrix(q)
                diff = [a - b for a, b in zip(pm, qm)]
                for slot, weight in spin:
                    scale = coeff * seam(x, end) * weight
                    accumulate(reference[slot], scale, qm)
                    accumulate(residual[slot], scale, diff)
        for i in range(5):
            for j in range(9):
                assert actual[x][i][j] == reference[i][j] + residual[i][j]
                nonzero += residual[i][j] != 0
    return comparisons, nonzero


def main():
    assert compose(RX, RY) != compose(RY, RX)
    assert seam(ROOT, (3, 0, 0, 0)) == -1
    flat_temporal = transport(True, ROOT, (1,) * PERIOD)
    assert flat_temporal == power(RX, PERIOD) != IDENTITY
    comparisons = nonzero = blocks = 0
    for flat in (True, False):
        eps2 = max(defect_squared(IDENTITY, transport(flat, x, (a, b, -a, -b)))
                   for x in SITES for a in range(1, 5) for b in range(a+1, 5))
        assert (eps2 == 0) == flat
        for descending in (False, True):
            for y in (ROOT, (1, 2, 0, 1), (2, 1, 1, 0)):
                n, changed = replay(flat, descending, y, eps2)
                assert (changed == 0) == flat
                comparisons += n
                nonzero += changed
                blocks += len(SITES) * 5
    print(f"OK: {comparisons} path comparisons, {blocks} spin-coefficient colour blocks,"
          f" {nonzero} nonzero curved residual entries; flat winding and thermal sign checked.")


if __name__ == "__main__":
    main()
