"""Check the physical centered placements, spin swap and folded determinant sign."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

from check_six_clover_sheet import clover_leaves


def check_faces(side):
    t = side//3
    faces = defaultdict(Counter)
    for time in (t-1, t, t+1):
        for root in product(range(side), repeat=3):
            for plane in combinations(range(4), 2):
                for path in clover_leaves((time, *root), plane, side):
                    face = frozenset((site, axis) for site, axis, _ in path)
                    faces[plane, face][time] += 1
    mass_faces = current_faces = shared_mass = 0
    for (plane, _), counts in faces.items():
        if 0 not in plane and t in counts:
            assert counts == {t: 4}
            mass_faces += 1
        if 0 in plane and t-1 in counts:
            assert counts[t-1] == 2 and counts[t+1] == 0
            assert counts[t] in (0, 2)
            shared_mass += int(counts[t] != 0)
            current_faces += 1
    assert mass_faces == shared_mass == 3*side**3
    assert current_faces == 6*side**3
    return mass_faces, current_faces, shared_mass


def folded(q, even_weight, odd_weight, time, side):
    return (odd_weight*(q**time-q**(side-time)),
            even_weight*(q**time+q**(side-time)))


def wedge(a, b):
    return a[0]*b[1] - a[1]*b[0]


def check_spin():
    checks = 0
    for side, a, b in product((12, 15, 18, 36, 39), (-3, -1, 0, 2, 3), (-2, 0, 1, 2)):
        t = side//3
        mag = folded(Fraction(3, 5), 3, a, t, side)
        elec = folded(Fraction(2, 3), 2, b, t-1, side)
        elec_at_t = folded(Fraction(2, 3), 2, b, t, side)
        tau = (-elec[1]/2, -elec[0]/2)
        value = (wedge(mag, tau) + wedge((7, -11), (0, 0)))/2
        assert 4*value == mag[1]*elec[1]-mag[0]*elec[0]
        assert 4*value >= (mag[1]-abs(mag[0]))*elec_at_t[1] > 0
        # The square of the two midpoint readouts is rational even for odd side.
        midpoint_squared = (2*3*2*2)**2 * (Fraction(3, 5)*Fraction(2, 3))**side
        assert (4*value)**2 >= midpoint_squared
        checks += 1
    return checks


if __name__ == '__main__':
    for side in (12, 15):
        print('period, magnetic faces, lower electric faces, shared mass faces:',
              side, *check_faces(side))
    print('exact signed spin and folded checks:', check_spin())
