"""Exact finite checks for signed_pressure.md. Run with python3 -I -B."""

from fractions import Fraction as Q
from itertools import product
from math import factorial


def verify_margins():
    epsilon = Q(1, 2592)
    c = Q(3999, 1000)
    assert 4 - epsilon >= c
    remainder = 3 / (4 * c**2) + 1 / (4 * c**3) + 6 / (4 * c**3 * (c - 3))
    endpoint = Q(3, 40)
    assert remainder < endpoint
    exp_lower = sum((-endpoint)**k / factorial(k) for k in range(4))
    assert c * exp_lower > Q(37, 10)
    assert Q(301, 100)**2 + 4 < Q(181, 50)**2
    assert 1 + epsilon <= Q(101, 100)
    assert sum(Q(5)**k / factorial(k) for k in range(7)) > 101
    ratio = Q(37, 10) / Q(181, 50)
    log_lower = (ratio - 1) / ratio
    slope = 6 * log_lower / (Q(101, 100) * 5)
    assert ratio == Q(185, 181) and slope > Q(1, 40)
    print(f"exact pressure margins: d >= {c * exp_lower}; slope >= {slope} > 1/40")


def closing_words(periods, length):
    for word in product((1, -1, 2, -2, 3, -3), repeat=length):
        displacement = [word.count(axis) - word.count(-axis) for axis in (1, 2, 3)]
        if all(delta % side == 0 for delta, side in zip(displacement, periods)):
            yield word


# Columns encode images of the three basis vectors of the real adjoint
# representation. These two proper quarter-turns are adjoints of SU(2) links.
IDENTITY = (1, 2, 3)
RX = (1, 3, -2)
RY = (-3, 2, 1)


def compose(a, b):
    return tuple((1 if j > 0 else -1) * a[abs(j) - 1] for j in b)


def inverse(a):
    columns = [0] * 3
    for i, j in enumerate(a, 1):
        columns[abs(j) - 1] = i if j > 0 else -i
    return tuple(columns)


def trace(a):
    return sum((entry == i) - (entry == -i) for i, entry in enumerate(a, 1))


def link(site, axis):
    choice = (sum((i + 1) * value for i, value in enumerate(site)) + axis) % 4
    return (RX, RY, compose(RX, RY), IDENTITY)[choice]


def holonomy(periods, start, word):
    site = list(start)
    value = IDENTITY
    for step in word:
        axis = abs(step) - 1
        other = site.copy()
        other[axis] = (other[axis] + (1 if step > 0 else -1)) % periods[axis]
        matrix = link(site, axis) if step > 0 else inverse(link(other, axis))
        value = compose(value, matrix)
        site = other
    assert tuple(site) == start
    return value


def verify_walks():
    assert compose(RX, RY) != compose(RY, RX)
    assert all(compose(matrix, inverse(matrix)) == IDENTITY for matrix in (RX, RY))
    total_words = 0
    for periods in product((3, 4, 5), repeat=3):
        counts = [sum(1 for _ in closing_words(periods, k)) for k in range(1, 5)]
        assert counts == [0, 6, 2 * periods.count(3), 90 + 2 * periods.count(4)]
        total_words += sum(counts)
    print(f"27 period triples: verified {total_words} returning words at lengths 1..4")
    for periods in ((3, 3, 3), (4, 4, 4), (3, 4, 5)):
        sites = tuple(product(*(range(side) for side in periods)))
        moments = []
        for k in range(1, 5):
            closed = tuple(closing_words(periods, k))
            full_trace = sum(trace(holonomy(periods, root, word))
                             for root in sites for word in closed)
            moments.append(Q(full_trace, 3 * len(sites) * 2**k))
        assert moments[:2] == [0, Q(3, 2)]
        assert abs(moments[2]) <= Q(3, 4) and 0 <= moments[3] <= 6
        print(f"noncommuting compact shifts {periods}: " + ", ".join(map(str, moments)))


def verify_negative_face():
    # Exact uniform-link Wilson AP benchmark on 4^3 x 2. The four spatial
    # phases have cos 1,0,-1,0. Both AP time phases have cos 0 and sin² 1.
    # The three-colour Pfaffian contributes (real²+sum sin²)^3 per momentum.
    spatial = (1, 0, -1, 0)
    volume = 2 * len(spatial)**3
    for mass in (-Q(1, 2592), Q(0), Q(1, 2592)):
        scalar_sum = Q(0)
        frobenius_sum = Q(0)
        endpoint_pf = Q(1)
        for cosines in product(spatial, repeat=3):
            sine_squared = 1 + sum(1 - value**2 for value in cosines)
            real = mass + 4 - sum(cosines)
            squared = real**2 + sine_squared
            scalar_sum += 2 * 6 * real / squared
            frobenius_sum += 2 * squared
            anchor_squared = (Q(301, 100) - sum(cosines))**2 + sine_squared
            endpoint_pf *= anchor_squared**6
        assert frobenius_sum / volume == (mass + 4)**2 + 4
        assert Q(1, 40) <= scalar_sum / volume <= 6 / (1 + mass)
        assert endpoint_pf <= (Q(301, 100)**2 + 4)**(3 * volume)
    # Same two-slice AP torus with a nontrivial SU(2) holonomy. On two
    # adjoint colours the seam holonomy cancels the antiperiodic sign.
    # The spatially and temporally constant mode has D=m there.
    seam = compose(RX, RX)
    assert seam == (1, -2, -3) and -seam[1] == 2
    mass = -Q(1, 2592)
    assert (mass + 4 - 4)**-1 == -2592
    print("flat AP 4^3 x 2: 3 signed-window masses, endpoint and Frobenius checks passed")
    print("twisted adjoint holonomy: negative mass constant-mode inverse = -2592")


if __name__ == "__main__":
    verify_margins()
    verify_walks()
    verify_negative_face()
