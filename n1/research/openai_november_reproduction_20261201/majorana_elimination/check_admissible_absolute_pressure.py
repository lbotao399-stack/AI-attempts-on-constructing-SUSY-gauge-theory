"""Exact seam, admissibility and action checks for tiled fundamental SU(2) links."""

from collections import Counter
from itertools import combinations, product


AXES = range(4)
PLANES = tuple(combinations(AXES, 2))
IDENTITY = (1, 0, 0, 0)


def multiply(a, b):
    r, x, y, z = a
    s, u, v, w = b
    return (r*s-x*u-y*v-z*w, r*u+x*s+y*w-z*v,
            r*v+y*s+z*u-x*w, r*w+z*s+x*v-y*u)


def star(a):
    return (a[0], -a[1], -a[2], -a[3])


def forward(x, axis, size):
    return tuple((v + (i == axis)) % size for i, v in enumerate(x))


def close_rotation(scale, axis, sign):
    # Numerator of a rational unit quaternion with denominator scale^2+1.
    world = [scale*scale-1, 0, 0, 0]
    world[1+axis] = 2*scale*sign
    return tuple(world)


def flat_gauge(x):
    tag = sum((i+1)*v for i, v in enumerate(x)) % 4
    return tuple(int(i == tag) for i in range(4))


def small_field(b):
    result = {}
    for x in product(range(b), repeat=4):
        for i in AXES:
            phi = close_rotation(256, (sum(x)+i) % 3, (-1)**(x[i]+i))
            result[x, i] = multiply(multiply(flat_gauge(x), phi),
                                    star(flat_gauge(forward(x, i, b))))
    return result


def boundary(x, b):
    return any(v in (0, b-1) for v in x)


def plaquette(links, x, i, j, size):
    first = multiply(links[x, i], links[forward(x, i, size), j])
    last = multiply(star(links[forward(x, j, size), i]), star(links[x, j]))
    return multiply(first, last)


def test_shape(n, b):
    B = (n//b)*b
    reference = small_field(b)
    core = lambda x: all(v < B for v in x)
    coordinates = lambda x: tuple(v % b if v < B else 0 for v in x)
    tile = lambda x: tuple(v//b for v in x)
    template_den = 256**2+1
    jitter_den = 1024**2+1
    den = template_den*jitter_den
    ref_id = (template_den, 0, 0, 0)
    full_links, box_links = {}, {}
    for x in product(range(n), repeat=4):
        for i in AXES:
            image = coordinates(x)
            ref = reference[image, i] if x[i] < B else ref_id
            jitter = close_rotation(1024, (sum(x)+2*i) % 3, (-1)**(i+x[i]))
            u = multiply(ref, jitter)
            full_links[x, i] = u
            if core(x):
                box_links.setdefault(tile(x), {})[image, i] = u
            # rho=1/4 and delta=rho/16=1/64, chord^2 = 2(1-Re U).
            assert 2*(den*template_den - sum(y*z for y, z in zip(u, ref)))*64**2 <= den*template_den
    def admissible(q, denominator, inverse_chord):
        assert sum(v*v for v in q) == denominator**2
        assert 2*(denominator - q[0])*inverse_chord**2 <= denominator
    for x in product(range(b), repeat=4):
        for i, j in PLANES:
            admissible(plaquette(reference, x, i, j, b), template_den**4, 8)
            for box in box_links.values():
                admissible(plaquette(box, x, i, j, b), den**4, 8)
    kinds = Counter()
    full_defect = boxes_defect = 0
    for x in product(range(n), repeat=4):
        for i, j in PLANES:
            q = plaquette(full_links, x, i, j, n)
            admissible(q, den**4, 4)
            full_defect += den**4 - q[0]
            locally_periodic = core(x) and x[i] % b != b-1 and x[j] % b != b-1
            if core(x):
                qb = plaquette(box_links[tile(x)], coordinates(x), i, j, b)
                boxes_defect += den**4 - qb[0]
                if locally_periodic:
                    assert q == qb
            if locally_periodic:
                kinds['internal'] += 1
            else:
                tails = (x, forward(x, i, n), forward(x, j, n), x)
                assert all(not core(y) or boundary(coordinates(y), b) for y in tails)
                kinds['crossing'] += 1
            # Recompute the unperturbed pullback word across wrap and constant steps.
            def edge(y, axis):
                return reference[coordinates(y), axis] if y[axis] < B else ref_id
            before = multiply(edge(x, i), edge(forward(x, i, n), j))
            after = multiply(edge(x, j), edge(forward(x, j, n), i))
            image_word = multiply(before, star(after))
            if x[i] < B and x[j] < B:
                assert image_word == plaquette(reference, coordinates(x), i, j, b)
            else:
                assert image_word == (template_den**4, 0, 0, 0)
                kinds['collapsed'] += 1
    assert abs(full_defect-boxes_defect) <= 2*den**4*kinds['crossing']
    assert kinds['crossing'] <= 12*n**4//b + 24*b*n**3
    return kinds


if __name__ == '__main__':
    counts = Counter()
    for n, b in [(6, 3), (7, 3), (8, 3), (7, 4)]:
        counts.update(test_shape(n, b))
    # The rational examples include noncommuting, noncentral SU(2) field values.
    fields = small_field(3)
    a, b = fields[(0, 0, 0, 0), 0], fields[(0, 0, 0, 0), 1]
    assert multiply(a, b) != multiply(b, a)
    print(f"{counts['internal']} internal and {counts['crossing']} crossing or leftover "
          f"plaquettes, {counts['collapsed']} collapsed reference faces, four exact action comparisons")
