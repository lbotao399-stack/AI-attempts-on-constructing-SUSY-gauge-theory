#!/usr/bin/env python3
"""Exact algebra and read-geometry controls for the curved plaquette frame.

Complexified quaternions with norm one represent SL(2,C). All scalars below
belong to Q(i); conjugating a quaternion negates its vector part and does
not conjugate i. These finite checks do not evaluate a conditional integral.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


@dataclass(frozen=True)
class G:
    """Gaussian rational; both components always use exact arithmetic."""

    re: F = F(0)
    im: F = F(0)

    def __add__(self, other):
        return G(self.re + other.re, self.im + other.im)

    def __sub__(self, other):
        return G(self.re - other.re, self.im - other.im)

    def __neg__(self):
        return G(-self.re, -self.im)

    def __mul__(self, other):
        return G(self.re * other.re - self.im * other.im,
                 self.re * other.im + self.im * other.re)

    def __truediv__(self, other):
        denom = other.re**2 + other.im**2
        return G((self.re * other.re + self.im * other.im) / denom,
                 (self.im * other.re - self.re * other.im) / denom)


ZERO, ONE = G(), G(F(1))
BASIS = tuple(tuple(ONE if i == j else ZERO for i in range(3)) for j in range(3))
UNIT = (ONE, ZERO, ZERO, ZERO)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), ZERO)


def cross(u, v):
    return tuple(u[(i + 1) % 3] * v[(i + 2) % 3]
                 - u[(i + 2) % 3] * v[(i + 1) % 3] for i in range(3))


def mul(a, b):
    if a == UNIT:
        return b
    if b == UNIT:
        return a
    u, v = a[1:], b[1:]
    return (a[0] * b[0] - dot(u, v),) + tuple(
        a[0] * y + b[0] * x + z for x, y, z in zip(u, v, cross(u, v)))


def inv(q):
    # Used at norm one only.
    return (q[0],) + tuple(-x for x in q[1:])


def act(q, v):
    p = mul(mul(q, (ZERO,) + v), inv(q))
    assert p[0] == ZERO
    return p[1:]


def axis_link(r, axis):
    cosine, sine = (1 - r*r)/(1 + r*r), 2*r/(1 + r*r)
    return (G(cosine),) + tuple(G(sine) if j == axis else ZERO for j in range(3))


def step(x, axis):
    return tuple((a + (j == axis)) % 2 for j, a in enumerate(x))


def face(edges, x, i, j):
    return mul(mul(edges[x, i], edges[step(x, i), j]),
               inv(mul(edges[x, j], edges[step(x, j), i])))


def columns(edges, x):
    a, b = face(edges, x, 0, 1)[1:], face(edges, x, 1, 2)[1:]
    aa, ab = dot(a, a), dot(a, b)
    return a, tuple(aa*y - ab*z for y, z in zip(b, a)), cross(a, b)


def change_frame(source, target, v):
    # When their invariant Gram data agree, the normalizing square roots in
    # F_target F_source^T cancel exactly. No complex sqrt algorithm is used.
    coords = [dot(s, v) / dot(s, s) for s in source]
    return tuple(sum((t[i]*u for t, u in zip(target, coords)), ZERO) for i in range(3))


def signed(q, flip):
    return tuple(-x for x in q) if flip else q


SITES = tuple(product(range(2), repeat=4))
ORIGIN = SITES[0]


def check_field(r, transverse):
    spatial = [axis_link(r, axis) for axis in range(3)]
    # A fourth-direction perturbation really moves a gauge class; its local
    # mixed-face half-trace is tested below. The ordered frame faces are spatial.
    links = {(x, i): (spatial[i] if i < 3 else UNIT) for x in SITES for i in range(4)}
    if transverse:
        links[ORIGIN, 3] = axis_link(r/7, 2)
        assert face(links, ORIGIN, 0, 3)[0] != ONE

    c, s = spatial[0][0], spatial[0][1]
    h, ell = G(F(2))*c*s*s*s, G(F(2))*c*c*s*s
    a, b = face(links, ORIGIN, 0, 1), face(links, ORIGIN, 1, 2)
    assert a == (ONE-G(F(2))*s*s*s*s, h, -h, ell)
    assert b == (a[0], ell, h, -h)
    aa, ab, bb = dot(a[1:], a[1:]), dot(a[1:], b[1:]), dot(b[1:], b[1:])
    assert aa == bb and ab == -(h*h)
    gram = aa*bb - ab*ab
    assert gram == dot(cross(a[1:], b[1:]), cross(a[1:], b[1:]))
    assert gram.im == 0 and gram.re > 0

    # A unit complex quaternion with nonreal coordinate, not a compact SU(2)
    # rotation. These gauge transformations test polynomial covariance; the
    # magnitudes of these finite probes are not claims about the tube width.
    boost = (G(F(5, 4)), G(F(0), F(3, 4)), ZERO, ZERO)
    gauges = {x: mul(boost if x[0] else UNIT,
                     axis_link(F(1 + x[3], 5), (x[1] + 2*x[2]) % 3)) for x in SITES}
    assert all(dot(g, g) == ONE for g in gauges.values())
    dressed = {(x, i): mul(mul(gauges[x], u), inv(gauges[step(x, i)]))
               for (x, i), u in links.items()}
    base = columns(links, ORIGIN)
    transported = {x: columns(dressed, x) for x in SITES}
    for x in SITES:
        for i, j in [(0, 1), (1, 2)]:
            assert face(dressed, x, i, j) == mul(mul(gauges[x], face(links, x, i, j)),
                                                   inv(gauges[x]))
        assert transported[x] == tuple(act(gauges[x], v) for v in base)
        for v in BASIS:
            assert change_frame(base, transported[x], v) == act(gauges[x], v)
    for (x, i), u in links.items():
        y = step(x, i)
        for v in BASIS:
            framed = act(dressed[x, i], change_frame(base, transported[y], v))
            assert change_frame(transported[x], base, framed) == act(u, v)
        # Independent signs of local site lifts change a representative only.
        # Test the selected sheet at these positive-half-trace probes.
        for sx, sy in product([False, True], repeat=2):
            rep = mul(mul(inv(signed(gauges[x], sx)), dressed[x, i]), signed(gauges[y], sy))
            assert rep == signed(u, sx != sy)
            assert rep[0].im == 0 and rep[0].re != 0
            assert signed(rep, rep[0].re < 0) == u

    # A second representation of the same target uses a different transverse
    # real field, related to the original by small, noncentral site rotations.
    # The reconstructed field and the transported endpoint frames agree.
    nearby = {x: axis_link(r**4 * (1+x[0]), (x[1]+x[2]+x[3]) % 3) for x in SITES}
    alternate_slice = {(x, i): mul(mul(nearby[x], u), inv(nearby[step(x, i)]))
                       for (x, i), u in links.items()}
    alternate_gauge = {x: mul(gauges[x], inv(nearby[x])) for x in SITES}
    assert alternate_slice != links
    for x in SITES:
        assert tuple(act(alternate_gauge[x], v) for v in columns(alternate_slice, x)) == transported[x]
    for (x, i), other_u in alternate_slice.items():
        y = step(x, i)
        assert mul(mul(alternate_gauge[x], other_u), inv(alternate_gauge[y])) == dressed[x, i]
        assert mul(mul(inv(nearby[x]), other_u), nearby[y]) == links[x, i]

    # A single wrong central sign on a temporal bond leaves both frame faces
    # and every adjoint link unchanged. A mixed fundamental face detects it.
    bad = links.copy()
    bad[ORIGIN, 3] = signed(bad[ORIGIN, 3], True)
    assert all(columns(bad, x) == base for x in SITES)
    for v in BASIS:
        assert act(bad[ORIGIN, 3], v) == act(links[ORIGIN, 3], v)
    good_trace, bad_trace = face(links, ORIGIN, 0, 3)[0], face(bad, ORIGIN, 0, 3)[0]
    assert good_trace != ZERO and bad_trace == -good_trace
    return a[0]


def check_geometry():
    # Constructive cover of a 1-enlarged native B-ball by 16 B-balls;
    # the same pointwise inclusions descend under periodic projection.
    for radius in (1, 2, 3):
        centers = tuple(product((-1, 1), repeat=4))
        for point in product(range(-radius-1, radius+2), repeat=4):
            assert any(max(abs(a-b) for a, b in zip(point, c)) <= radius for c in centers)
        assert all(max(map(abs, c)) <= radius for c in centers)  # common origin
    # Face-stencil read census for each orientation: both endpoint frame
    # stencils lie within distance 2 of the oriented bond tail.
    zero = (0, 0, 0, 0)
    axes = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    for mu in range(4):
        for endpoint in (zero, axes[mu]):
            for i, j in ((0, 1), (1, 2)):
                for use_i, use_j in product(range(2), repeat=2):
                    v = tuple(p + use_i*s + use_j*t for p, s, t in zip(endpoint, axes[i], axes[j]))
                    assert max(abs(a-b) for a, b in zip(v, endpoint)) <= 1
                    assert max(map(abs, v)) <= 2


def check_replica():
    # Centered PCalc.Chart.replica at L=3. Inspect all two crossing digits
    # for every coarse oriented positive face on the four-period torus. Other
    # two offsets are chosen at alternating cell corners, including seams.
    # This checks the straight shift only, not equality of arbitrary tags.
    period, ratio = 4, 3
    fine_period = period * ratio

    def advance(x, axis):
        return tuple((a + (i == axis)) % fine_period for i, a in enumerate(x))

    def coarse_advance(x, axis):
        return tuple((a + (i == axis)) % period for i, a in enumerate(x))

    @lru_cache(maxsize=None)
    def coarse_link(x, axis):
        digit = sum((j+1)*a for j, a in enumerate(x))
        return axis_link(F(1 + (digit + axis) % 3, 13), (axis + x[3]) % 3)

    def parent(x):
        return tuple(((a+1)//ratio) % period for a in x)

    @lru_cache(maxsize=None)
    def fine_link(x, axis):
        cell = parent(x)
        return UNIT if parent(advance(x, axis)) == cell else coarse_link(cell, axis)

    def product_face(get_link, move, x, i, j):
        return mul(mul(get_link(x, i), get_link(move(x, i), j)),
                   inv(mul(get_link(x, j), get_link(move(x, j), i))))

    bounds = range(-1, 2)
    fine_cases = straight_cases = 0
    coarse_prices = set()
    for x in product(range(period), repeat=4):
        for i in range(4):
            for j in range(i+1, 4):
                reference = product_face(coarse_link, coarse_advance, x, i, j)
                price = ONE - reference[0]
                assert price.im == 0 and price.re >= 0
                coarse_prices.add(price)
                fine_sum = ZERO
                for a, b in product(bounds, repeat=2):
                    offset = [(-1)**(k+sum(x)) for k in range(4)]
                    offset[i], offset[j] = a, b
                    u = tuple((ratio*t+d) % fine_period for t, d in zip(x, offset))
                    p = product_face(fine_link, advance, u, i, j)
                    assert p == (reference if a == b == 1 else UNIT)
                    fine_sum += ONE - p[0]
                    fine_cases += 1
                assert fine_sum == price
            for a in bounds:
                offset = [(-1)**(k+sum(x)) for k in range(4)]
                offset[i] = a
                u = tuple((ratio*t+d) % fine_period for t, d in zip(x, offset))
                path = UNIT
                for _ in range(ratio):
                    path = mul(path, fine_link(u, i))
                    u = advance(u, i)
                assert path == coarse_link(x, i)
                straight_cases += 1
    assert len(coarse_prices) > 2
    assert mul(coarse_link(ORIGIN, 0), coarse_link(ORIGIN, 1)) != mul(
        coarse_link(ORIGIN, 1), coarse_link(ORIGIN, 0))
    return fine_cases, straight_cases


def check_polar_noise():
    # Quaternion generators represent -i sigma_j. Thus a real unit q has
    # Pauli vector a=-q[1:], and exp(r n.sigma) has vector +i sinh(r) n.
    # P=I includes every actual tag on the vacuum fine field. Other P test
    # the group identity for compact predictions, not a claim about tag law.
    samples = (UNIT, signed(UNIT, True), axis_link(F(1, 3), 2),
               axis_link(F(-1), 1), mul(axis_link(F(2, 5), 0), axis_link(F(1, 4), 1)))
    directions = (*BASIS, (G(F(3, 5)), ZERO, G(F(4, 5))))
    count = 0
    for h in (F(1), F(9, 8), F(5, 4), F(2)):  # h=exp(r)
        ch, sh = (h + 1/h)/2, (h - 1/h)/2
        for n in directions:
            boost = (G(ch),) + tuple(G(F(0), sh*x.re) for x in n)
            assert dot(n, n) == ONE and dot(boost, boost) == ONE
            for v, p in product(samples, repeat=2):
                real = mul(v, inv(p))
                assert dot(real, real) == ONE and all(x.im == 0 for x in real)
                halftrace = mul(mul(boost, v), inv(p))[0]
                assert halftrace == G(ch*real[0].re, -sh*dot(n, real[1:]).re)
                assert abs(halftrace.im) <= sh
                assert abs(halftrace.re-real[0].re) <= ch-1
                count += 1
    return count


def check_flat_contact():
    # At vacuum the 81 coefficients of a centered elementary cell row are
    # 1/9 in magnitude, also when a thermal wrap supplies a minus sign.
    # Disjoint cell rows have zero cross term. Only this flat history is tested.
    row_square = sum(F((-1 if dt < 0 else 1), 9)**2
                     for _, _, _, dt in product(range(-1, 2), repeat=4))
    assert row_square == 1
    contact = F(0)
    for n in range(1, 17):
        contact = (1 + row_square * contact)/3
        assert contact == (1 - F(1, 3**n))/2
        if n > 1:
            assert contact > F(1, 3**n)


if __name__ == "__main__":
    traces = {check_field(r, transverse) for r in (F(1, 10), F(1, 23), F(1, 47))
              for transverse in (False, True)}
    assert len(traces) == 3  # three gauge-inequivalent spatial templates
    check_geometry()
    fine_cases, straight_cases = check_replica()
    polar_cases = check_polar_noise()
    check_flat_contact()
    print("PASS: 6 exact 4D torus fields, 192 plaquette conjugations, 288 frame-axis checks,")
    print("      1152 canonical adjoint edge-axis checks, 1536 site-lift sign pairs,")
    print("      384 two-chart edge overlaps, 6 central-defect negative controls,")
    print("      native halo and endpoint stencils.")
    print(f"PASS: {fine_cases} centered-replica face checks, {straight_cases} straight paths.")
    print(f"PASS: {polar_cases} polar trace and price checks, 16 flat elementary contact depths.")
