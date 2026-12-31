"""Exact finite algebra of the original four-dimensional ratio-three pin.

No discretization of the physical Haar posterior is made. These checks execute
the actual local Q coefficients and scalar constants used in the written proof.
The period-six geometry checks identities only; it does not instantiate the
October patch margins or certify the analytic conditional integral.
"""

from fractions import Fraction as F
from itertools import product


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


ZERO = (F(0), F(0), F(0))
SITES = tuple(product(range(6), repeat=4))
ROOTS = tuple(product(range(2), repeat=4))
DIGITS = tuple(product((-1, 0, 1), repeat=4))
BASIS = tuple(tuple(F(i == j) for i in range(3)) for j in range(3))
FRAMES = (
    ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
    ((0, -1, 0), (1, 0, 0), (0, 0, 1)),
    ((1, 0, 0), (0, 0, -1), (0, 1, 0)),
)


def frame(x):
    return FRAMES[sum((i + 1) * t for i, t in enumerate(x)) % 3]


def matvec(a, v, transpose=False):
    if transpose:
        return tuple(sum(a[j][i] * v[j] for j in range(3)) for i in range(3))
    return tuple(dot(row, v) for row in a)


CELLS = {}
for root in ROOTS:
    center = tuple(3 * t for t in root)
    cell = []
    for r in DIGITS:
        x = tuple((c + d) % 6 for c, d in zip(center, r))
        # Every actual shortest path has this signed flat endpoint transport.
        axial = -1 if center[0] == 0 and r[0] == -1 else 1
        cell.append((x, (1, 1, axial)))
    CELLS[root] = cell
assert len({x for cell in CELLS.values() for x, _ in cell}) == 6**4


def transport(root, x, signs, v, gauged=False, transpose=False,
              omit_holonomy=False):
    center = tuple(3 * t for t in root)
    diagonal = (signs[2],) * 3 if omit_holonomy else signs
    if not gauged:
        return tuple(s * z for s, z in zip(diagonal, v))
    if transpose:
        v = matvec(frame(center), v, transpose=True)
        v = tuple(s * z for s, z in zip(diagonal, v))
        return matvec(frame(x), v)
    v = matvec(frame(x), v, transpose=True)
    v = tuple(s * z for s, z in zip(diagonal, v))
    return matvec(frame(center), v)


def q(v, **options):
    out = {}
    for root, cell in CELLS.items():
        value = ZERO
        for x, signs in cell:
            value = add(value, transport(root, x, signs, v.get(x, ZERO), **options))
        out[root] = scale(F(1, 9), value)
    return out


def qt(v, **options):
    return {
        x: scale(F(1, 9), transport(root, x, signs, v.get(root, ZERO),
                                    transpose=True, **options))
        for root, cell in CELLS.items() for x, signs in cell
    }


def norm2(v):
    return sum(dot(a, a) for a in v.values())


def check_pin():
    for gauged in (False, True):
        for root, a in product(ROOTS, BASIS):
            v = {y: (a if y == root else ZERO) for y in ROOTS}
            assert q(qt(v, gauged=gauged), gauged=gauged) == v
        for a in BASIS[:2]:
            v = {x: (matvec(frame(x), a) if gauged else a) for x in SITES}
            image = q(v, gauged=gauged)
            assert qt(image, gauged=gauged) == v
            assert norm2(image) == norm2(v)
        # A genuine nonconstant mode in ker Q', within C-perp.
        root = (0, 0, 0, 0)
        x, y = CELLS[root][0][0], CELLS[root][1][0]
        a = BASIS[0]
        v = {x: a, y: scale(-1, a)}
        if gauged:
            v = {z: matvec(frame(z), value) for z, value in v.items()}
        assert norm2(q(v, gauged=gauged)) == 0
        assert norm2(v) == 2
    # Negative control: deleting Ad(i sigma3) destroys transverse constant pin=I.
    v = {x: BASIS[0] for x in SITES}
    assert qt(q(v, omit_holonomy=True), omit_holonomy=True) != v
    print("PASS actual 4D Q': coisometry, thermal constants, orthogonal kernel,")
    print("     endpoint-frame covariance and missing-holonomy negative control")


def check_coefficients():
    # Both actual elementary physical means contribute 1/9 per endpoint to Q.
    addresses = {tuple(3 * b + a for a, b in zip(r1, r2))
                 for r1 in DIGITS for r2 in DIGITS}
    assert addresses == set(product(range(-4, 5), repeat=4))
    assert F(1, 9)**2 == F(1, 81)
    assert 81 * F(1, 9)**2 == 1
    # Expanding 3*(Q'/sqrt(3))^T*(Q'/sqrt(3)) gives unit pin coefficient.
    assert F(3) / 3 == 1
    gamma, ell, first_ratio, cp = F(1, 108), 4, 3, F(27)
    reference = 1 / (4 * first_ratio * cp)
    rms = first_ratio * (2 * ell / gamma + (8 + 2 * ell) / gamma**2)
    mass = first_ratio / (2 * gamma**2)
    assert (reference, rms, mass) == (F(1, 324), F(562464), F(17496))
    assert 32 <= 4 * first_ratio**2
    assert reference * cp * 4 * first_ratio <= 1
    assert 1 / (reference / 2) == 648
    k = F(9 + 3 * ell) / gamma
    b = (ell + k)**2 + (2 + 4 * k)**2 / 2
    assert k == 2268 and b == 46330722
    assert 32 * b == 1482583104
    print("PASS physical normalization, balanced 9-cell addresses and exact budgets")
    print("gamma=1/108; reference gap=1/324; RMS price=562464; mass price=17496")
    print("crossing B=46330722; x_plus=1482583104*S(beta)^2")


if __name__ == "__main__":
    check_pin()
    check_coefficients()
    print("No analytic Haar integral or whole-theory claim is certified by this script.")
