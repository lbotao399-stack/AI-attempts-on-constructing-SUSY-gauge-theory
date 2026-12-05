"""Exact controls for the action constants, additive cell Stokes formula and surface symbol."""
from fractions import Fraction
from itertools import combinations, product
from math import prod

F = Fraction


def check_action_constants():
    dmax = F(1, 100)
    h = F("1.00002")
    rotation = F("1.001")
    assert h**2 * (1 - dmax**2 / 4) > 1
    assert rotation * (1 - (h * dmax)**2 / 6) > 1
    assert h * rotation + 2 * h**2 * dmax < F("1.03")
    assert h * (rotation + 2) < F("3.02")
    assert 2 * h**2 < F("3.02")
    assert h * rotation < F("1.003")
    assert 30 * (F(".184") - F(".001"))**2 > 1
    caps = list(map(F, [".008334", ".008580", ".008841", ".009118", ".009413"]))
    gains = list(map(F, ["1.0250", "1.0257", "1.0265", "1.0274"]))
    assert F(1, 120) < caps[0] < caps[-1] < dmax
    for d, next_d, gain in zip(caps, caps[1:], gains):
        assert max(F("1.003") * d, d + F("3.535") * d*d) < next_d
        a = 1 + 2 * F("1.03") * F(".184") * d
        b = 4 * F("3.02") * F(".184") * d
        assert max(a*a + a*b, b*b + F("1.003")**2 + a*b) < gain
    assert prod(gains) == F(4435092962157, 4000000000000) < F(10, 9)
    assert F(4, 50)**2 < 1 - 30 * F(1, 50)
    assert 4 - 3 * F(9, 5) + F(3, 2) * F(14, 15) == 0


def shift(x, axis):
    return tuple(v + (i == axis) for i, v in enumerate(x))


def average(function, x, axes):
    values = [x]
    for axis in axes:
        values += [shift(y, axis) for y in values]
    return sum(map(function, values), F(0)) / len(values)


def test_stokes(side, seed):
    # Independent oriented fundamental colour coordinates. A deterministic
    # integer stencil suffices because both expressions are quadratic.
    def potential(x, axis, colour):
        n = seed + 11 * axis + 23 * colour
        for v in x:
            n = (43*n + 17*v + 7)**2 % 997
        return n - 500

    def curl(x, i, j, colour):
        return (potential(shift(x, i), j, colour) - potential(x, j, colour)
                - potential(shift(x, j), i, colour) + potential(x, i, colour))

    axes = tuple(range(4))
    def bulk(x, colour):
        total = F(0)
        for j, k, l, sign in [(1, 2, 3, 1), (2, 1, 3, -1), (3, 1, 2, 1)]:
            left = average(lambda y: curl(y, 0, j, colour), x, (k, l))
            right = average(lambda y: curl(y, k, l, colour), x, (0, j))
            total += 2 * sign * left * right
        return total

    def face(x, normal, colour):
        tangents = [i for i in axes if i != normal]
        total = F(0)
        for offset in range(3):
            i, j, k = tangents[offset:] + tangents[:offset]
            left = average(lambda y: potential(y, i, colour), x, (j, k))
            right = average(lambda y: curl(y, j, k, colour), x, (i,))
            total += left * right
        return total

    volume = sum(bulk(x, colour) for x in product(range(side), repeat=4)
                 for colour in range(3))
    boundary = F(0)
    for normal in axes:
        for other in product(range(side), repeat=3):
            lo = other[:normal] + (0,) + other[normal:]
            hi = other[:normal] + (side,) + other[normal:]
            for colour in range(3):
                boundary += (-1)**normal * (face(hi, normal, colour) - face(lo, normal, colour))
    assert boundary == volume
    assert volume != 0


def check_surface_symbol():
    # Gaussian integers and dyadic halves here are exactly representable.
    for phase in product((1, -1, 1j, -1j), repeat=3):
        s = [(1 + z) / 2 for z in phase]
        d = [z - 1 for z in phase]
        matrix = [[0j] * 3 for _ in phase]
        for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
            weight = (s[j] * s[k]).conjugate() * s[i]
            matrix[i][k] += weight * d[j]
            matrix[i][j] -= weight * d[k]
        for i, j in combinations(range(3), 2):
            assert matrix[i][j] == matrix[j][i].conjugate()
        trace = sum(matrix[i][j] * matrix[j][i] for i in range(3) for j in range(3))
        lam = sum((z * z.conjugate()).real for z in d)
        assert trace == 2 * lam * prod((z * z.conjugate()).real for z in s)



def check_surface_enclosure():
    # Constant Laurent coefficient of S^n times the three cosine squares.
    from collections import defaultdict
    coefficients = {(0, 0, 0): 1}
    partial = F(0)
    for n in range(25):
        constant = sum(coefficients.get(v, 0) * 2**v.count(0)
                       for v in product((-1, 0, 1), repeat=3))
        partial += F(6 * constant, 64 * 10**(n + 1))
        following = defaultdict(int)
        for v, multiplicity in coefficients.items():
            for axis in range(3):
                for sign in (-1, 1):
                    neighbor = list(v)
                    neighbor[axis] += sign
                    following[tuple(neighbor)] += multiplicity
        coefficients = following
    remainder = F(6, 32) * F(3, 5)**25
    assert partial == F(113749903578496343835927, 10**24)
    assert partial + remainder == F(568752183231984525089139, 5 * 10**24)


def check_ray_interpolation():
    from math import factorial
    for n in range(2, 33):
        nodes = [F(1, 4) + F(i, 4*(n - 1)) for i in range(n)]
        weights = [prod(-y / (x - y) for y in nodes if y != x) for x in nodes]
        assert sum(weights) == 1
        for degree in range(1, n):
            assert sum(w * x**degree for w, x in zip(weights, nodes)) == 0
        assert sum(map(abs, weights)) <= F((4*(n - 1))**(n - 1), factorial(n - 1))


if __name__ == "__main__":
    check_action_constants()
    check_surface_enclosure()
    check_ray_interpolation()
    for side, seed in product((1, 2, 3), (1, 19)):
        test_stokes(side, seed)
    check_surface_symbol()
    print("4 exact distortion factors, 6 oriented bulk/boundary equalities, 64 Fourier symbols, surface enclosure, 31 ray interpolants: pass")
