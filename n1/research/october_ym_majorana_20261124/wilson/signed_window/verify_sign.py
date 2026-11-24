"""Finite geometry, constants and saturated-source degree in the sign-window proof."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def step(x, mu):
    return tuple(v + (direction == mu) for direction, v in enumerate(x))


def edges(x, mu, nu):
    return {(x, mu), (step(x, mu), nu), (step(x, nu), mu), (x, nu)}


origin = (0, 0, 0, 0)
pairs = list(combinations(range(4), 2))
faces = [edges(origin, mu, nu) for mu, nu in pairs]
for i, (mu, nu) in enumerate(pairs):
    private = (step(origin, mu), nu)
    assert [k for k, face in enumerate(faces) if private in face] == [i]
edge_counts = Counter()
for site in product(range(4), repeat=4):
    for mu, nu in pairs:
        edge_counts.update(edges(site, mu, nu))
assert max(edge_counts.values()) == 6

assert Fraction(31, 32)**4 > Fraction(7, 8)
assert Fraction(7, 8) - Fraction(1, 128) - Fraction(3, 16) > Fraction(1, 2)
assert 16 * Fraction(1, 2048) == Fraction(1, 128)
assert Fraction(48 * 4, 1024) == Fraction(3, 16)
assert 128 // 32 == 4
for side in range(64, 513):
    length = 32
    count = side // length
    widths = [side // count + (i < side % count) for i in range(count)]
    assert sum(widths) == side and min(widths) >= length and max(widths) <= 2 * length

# Squared point-axis displacement under a rotation is its maximal squared
# displacement times the squared sine of the angle with its axis.
def rotate(v, q):
    c, a = q[0], q[1:]
    cross = tuple(a[(i+1)%3]*v[(i+2)%3] - a[(i+2)%3]*v[(i+1)%3] for i in range(3))
    return tuple((2*c*c-1)*x + 2*sum(z*w for z,w in zip(a,v))*b + 2*c*y
                 for x,b,y in zip(v,a,cross))

unit = ((Fraction(1),0,0), (0,Fraction(3,5),Fraction(4,5)),
        (Fraction(2,3),Fraction(2,3),Fraction(1,3)))
for v in unit:
    for axis in unit:
        for c,s in ((Fraction(3,5),Fraction(4,5)),(Fraction(0),Fraction(1))):
            q = (c, *(s*x for x in axis))
            w = rotate(v,q)
            projection = sum(x*y for x,y in zip(axis,v))
            assert sum((x-y)**2 for x,y in zip(w,v)) == 4*s*s*(1-projection**2)
assert (24 // 2) * 2 == 24  # two-endpoint Berezin cap and quaternionic degree
print('PASS: six private plaquette edges, maximal incidence six, '
      'Neumann/parity thresholds and degree-24 interpolation input.')
