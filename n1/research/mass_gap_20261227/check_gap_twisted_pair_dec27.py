#!/usr/bin/env python3
"""Exact controls for Band, Pair, Functional and Nonvanishing.

Use python3 -I -B -W error. All arithmetic is integral or rational.
Each calculation checks a finite identity in the proof, not an analytic limit.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path


# Direct inputs at 6014833c8c867d2ed4291d3f3c4c06a9a8e8d0c1.
PINS = {
    "chiral_bilinear_separation_law": "8293366e08570ef85a84c8eb35f9a8f85281594c",
    "overlap_antiperiodic_common_dec25": "7b906167516995dad0b39bbe0d74309ae5ea4eb4",
    "overlap_antiperiodic_hierarchy_dec25": "d952bce1348f10fc89a440d6ccea41c82a26e0b8",
    "overlap_charged_action_dec25": "6d9d9c3b0f2f35b0856586b211cf4c278dc2e548",
    "overlap_charged_measures_dec25": "c95dc4d0c3ae2887d4650edd39ced0b3a5014bcc",
    "overlap_charged_powers_dec25": "0becea78f48aaa7516c8513f9be4e1d338b00cfa",
    "overlap_chiral_ring_relation_dec27": "4629843c811d36c8e112872260f01e1b62331204",
    "overlap_composite_contacts_dec25": "02e29204efe6f5ff3735143eb36d3046fb870056",
    "overlap_division_connected_dec24": "410a60374454c009fc491f795d845805283f7f17",
    "overlap_division_insertions_dec24": "580320f6fd4bbbce6466c0472710532b7ed59b82",
    "overlap_division_inverse_dec24": "f12ef0115a40495304f9fa842698258455c299b8",
    "overlap_division_local_dec24": "4eaabd8fabdb19f3d377fe7701b94e11e091efe7",
    "overlap_division_small_dec24": "f96d956f87a57a263ab083e8f49b8460e0f8896c",
    "overlap_division_tests_dec24": "91e6fc7d795a6984db065e1c4855a78dffcd575b",
    "overlap_occupied_bands_dec24": "f7332454fb005e30cec2a97a8cb97eaced2631b5",
    "overlap_occupied_components_dec24": "78e89b5f5123d3c7a9104642d7f2c4751a5217e4",
    "overlap_occupied_readings_dec24": "a92a78a081cec9d934485e182e62f6b4763a7286",
    "overlap_occupied_repair_dec24": "675aca93ccc4f06c717cfcd21657901feff34368",
    "overlap_occupied_startup_dec24": "71c4234fcddd2237c65bbe7ace0651e1700e4e4d",
    "overlap_occupied_stationary_dec24": "be6db9289afcec35ad04616a858153b785a437dd",
    "overlap_occupied_words_dec24": "72170af7001bbbb355ebe1409d7f09eb4df5b1f1",
    "overlap_order_common_dec26": "c52916b3d8e57018f014a0f874db2deba93bd059",
    "overlap_order_marks_dec26": "8f15ec7cbb92f9f578b34d0b69d17cec24aed34b",
    "overlap_running_witness_dec25": "fc25eb5e0e1942bc56f8295f3e91f6762e24fed1",
    "overlap_schedule_bands_dec26": "74bd292239c35addb62e0774ca61a0914f78a452",
    "overlap_schedule_charge_equivariance_dec27": "774f7d196de902755b396a1c8f978bb5ead849b0",
    "overlap_schedule_columns_dec26": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "overlap_schedule_common_dec26": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "overlap_schedule_expansion_dec27": "d30933e9051322c756825cefb24e514532ac7276",
    "overlap_schedule_field_equations_dec26": "674823e519b703f01a1f50f78ac91f3258a65b38",
    "overlap_schedule_limits_dec26": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "overlap_schedule_older_fields_dec26": "9619a59c52f07cfea9d24405b46bfa1a675e0575",
    "overlap_schedule_products_dec26": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_short_distance_dec26": "405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2",
    "overlap_schedule_step_dec26": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_schedule_symmetry_dec26": "3d37f7dc1b91786a7556e9a66f32785911267f97",
    "overlap_schedule_translations_dec26": "5f988c639db34254db83b538ce41e709b3d2a66e",
    "overlap_supercharge_algebra_dec25": "5d6e73239bb2937d3225e85794f27910c7446791",
    # The selected e=0 theorem uses the cutoff-first correction in #2889.
    "overlap_vacuum_energy_zero_dec26": "9add3260ec356234e2830f08dcce1a0f779e7396",
    "vacuum_pressure_common_zeros": "10fcddb9b5d765c1300fd2f470cf86b93bdba150",
    "smooth_thermal_singular_values": "154a1450f519a8c53060da8484afc4ce9901749d",
    "thermal_charge_one": "0fe92b78b7991192b601a93c7a769c1a06405871",
    "gap_curl_locality_dec27": "245ece04edc5cc37323482d22c8e54d2e7b28239",
    "gap_sector_dec27": "83446d92ef8b538238f644477c7d1870041ae275",
    "gap_separated_descent_dec27": "a046b43518cbd0b8e5e67475ab84aad0e2a076db",
}

COUNT = Counter()


def check(name, value):
    if not value:
        raise AssertionError(name)
    COUNT[name] += 1


def pins():
    local = Path(__file__).resolve().parent
    other = local.parent / "overlap_adjoint_20261205"
    for name, expected in PINS.items():
        directory = local if name.startswith("gap_") else other
        data = (directory / (name + ".md")).read_bytes()
        check("input", sha1(b"blob %d\0" % len(data) + data).hexdigest() == expected)


def slot(v, ket, create=True):
    out = defaultdict(int)
    for i, x in enumerate(v):
        if not x:
            continue
        bit = 1 << i
        for mask, y in ket.items():
            if bool(mask & bit) == create:
                continue
            sign = (-1)**((mask & (bit-1)).bit_count())
            out[mask ^ bit] += sign*x*y
    return {i: x for i, x in out.items() if x}


def pair(line):
    first = [x for y in line for x in (y, 0)]
    second = [x for y in line for x in (0, y)]
    return slot(first, slot(second, {0: 1}))


def graph():
    # Four paired lines, the first three plus. Original normalized line h/5.
    # For each offset w = k*h+v, v orthogonal to h, the graph on h/5 is
    # w/(5*k). Its plus projection has reduced determinant A/(25*k^2).
    h = (1, 2, 2, 4)
    for k, v in ((1, (0,)*4), (7, (2, -1, 2, -1)), (11, (-2, 3, 0, -1))):
        check("orthogonal displacement", sum(x*y for x, y in zip(h, v)) == 0)
        w = [k*x + y for x, y in zip(h, v)]
        a = sum(x*x for x in w[:3])
        check("paired determinant", 0 < F(a, 25*k*k) < 1)
        # Clear 25 in each projected slot. Additionally clear A in each
        # conjugated slot. E and its complement are marked separately.
        parts, holes, changed, removed, marked, unmarked = [], [], [], [], [], []
        for i in range(8):
            hole = [h[i//2]*h[j//2]*int(i%2 == j%2) for j in range(8)]
            c = [25*int(i == j)-y for j, y in enumerate(hole)]
            pc = [sum(w[t]*c[2*t+b] for t in range(3)) for b in range(2)]
            u = [a*c[j] if j < 6 else a*c[j]-w[3]*pc[j%2] for j in range(8)]
            z = [a*hole[j]+(w[j//2]*w[3]*hole[6+j%2] if j < 6 else 0)
                 for j in range(8)]
            e = [a*c[j]-w[j//2]*pc[j%2] if j < 6 else 0 for j in range(8)]
            parts.append(c)
            holes.append(hole)
            changed.append(u)
            removed.append(z)
            marked.append(e)
            unmarked.append([x-y for x, y in zip(u, e)])
            for b in range(2):
                check("missing subspace", sum(w[t]*e[2*t+b] for t in range(4)) == 0)
        hits = Counter()
        for r in range(3):
            for hs in combinations(range(8), r):
                original, displaced = pair(w), pair(w[:3]+[0])
                for j in reversed(hs):
                    original = slot(holes[j], original, False)
                    displaced = slot(removed[j], displaced, False)
                for ps in combinations(range(8), 4+r):
                    raw, conjugated = original, displaced
                    poly = [displaced]
                    for j in reversed(ps):
                        raw = slot(parts[j], raw)
                        conjugated = slot(changed[j], conjugated)
                        prev = poly
                        poly = [defaultdict(int) for _ in range(len(prev)+1)]
                        for t, state in enumerate(prev):
                            for shift, col in enumerate((unmarked[j], marked[j])):
                                for mask, val in slot(col, state).items():
                                    poly[t+shift][mask] += val
                    value = raw.get(63, 0)
                    coeff = [term.get(63, 0) for term in poly]
                    hits[r] += value != 0
                    check("four missing factors", coeff[:4] == [0]*4)
                    check("conjugation", value*a**(r+len(ps)) == conjugated.get(63, 0))
                    check("recombination", sum(coeff) == conjugated.get(63, 0))
                    if value:
                        check("second division fails", F(a, 25*k*k)*value != value)
        check("hole sectors tested", all(hits[r] for r in range(3)))


class G:
    """Gaussian integer. Multiplication never converts to a floating point type."""

    def __init__(self, a, b=0):
        self.a, self.b = a, b

    def __add__(self, other):
        other = other if isinstance(other, G) else G(other)
        return G(self.a+other.a, self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = other if isinstance(other, G) else G(other)
        return G(self.a*other.a-self.b*other.b, self.a*other.b+self.b*other.a)

    __rmul__ = __mul__

    def __eq__(self, other):
        other = other if isinstance(other, G) else G(other)
        return self.a == other.a and self.b == other.b

    def conjugate(self):
        return G(self.a, -self.b)


def mul(a, b):
    return [[sum(u*v for u, v in zip(row, col)) for col in zip(*b)] for row in a]


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def star(a):
    return [[z.conjugate() for z in col] for col in zip(*a)]


def det4(a):
    return sum((-1)**sum(i > j for i, j in combinations(p, 2)) *
               prod(a[i][p[i]] for i in range(4)) for p in permutations(range(4)))


def mixed(u, v):
    return sum(a[0][1]*b[2][3]-a[0][2]*b[1][3]+a[0][3]*b[1][2]
               for a, b in ((u, v), (v, u)))


def pairing():
    # E consists of four 2 by 4 blocks (1,Q)/2. We work with 2E.
    one, j = [[1, 0], [0, 1]], [[0, 1], [-1, 0]]
    phase = [[G(0, 1), 0], [0, G(0, -1)]]
    units = [one, j, phase, mul(phase, j)]
    jj = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
    fails = False
    for p, q in permutations(units, 2):
        blocks = [[row + [s*x for x in z] for row, z in zip(one, unit)]
                  for unit in (p, q) for s in (1, -1)]
        full = sum(blocks, [])
        check("paired isometry", mul(star(full), full) ==
              [[4*int(i == k) for k in range(4)] for i in range(4)])
        profiles = [tuple(int(i == k) for k in range(4)) for i in range(4)]
        profiles.extend(((1, 2, 0, 0), (0, 0, 1, 2), (2, 3, 5, 7), (1, 1, 1, 1)))
        moments = []
        for f in profiles:
            weighted = [[f[i//2]*z for z in row] for i, row in enumerate(full)]
            h = mul(star(full), weighted)
            creator = mul(h, jj)
            pullback = mul(jj, h)
            check("congruence", creator == mul(mul(jj, pullback), star(jj)))
            check("skew", all(creator[i][k] == -creator[k][i]
                              for i, k in product(range(4), repeat=2)))
            fails |= creator != pullback
            moments.append((f, h, creator, pullback))
        for (f, h, u, up), (g, k, v, vp) in product(moments, repeat=2):
            direct = sum(f[i]*g[r]*det4(blocks[i]+blocks[r])
                         for i, r in product(range(4), repeat=2) if f[i]*g[r])
            check("polarization", direct == mixed(u, v) == mixed(up, vp))
            check("half trace", 4*direct == tr(h)*tr(k)-2*tr(mul(h, k)))
            check("reality", direct >= 0 if isinstance(direct, int)
                  else (direct.b == 0 and direct.a >= 0))
        h, k = moments[4][1], moments[5][1]
        check("noncommuting compressions", mul(h, k) != mul(k, h))
        check("positive disjoint pair", mixed(moments[4][2], moments[5][2]) == 18)
    check("wrong matrix order detected", fails)


def powers():
    # At n=x^(1/4) S^(-alpha), retain a gain in both of Pair (7).
    for alpha in (F(1, 4), F(3, 8), F(1, 2)):
        gains = (1-2*alpha, 4*alpha-1)
        check("both scale inequalities", (min(gains) > 0) == (alpha == F(3, 8)))
        if alpha == F(3, 8):
            check("two gains", gains == (F(1, 4), F(1, 2)))
    check("power of three", 3**4 == 81)
    check("root factors", 2*4 - 4*2 == 0)
    check("one L2 replacement", 2-1 - 3*2 + 4 == -1)
    eps = F(1, 100)
    check("empty word", 3*eps/2 + eps + eps == F(7, 200) < F(1, 10))
    for w in (F(i, 2) for i in range(6, 14)):
        check("shell", 3 + w + F(1, 2) + 1 - (F(7, 2)+w) - F(1, 10) == F(9, 10))
    check("chiral profiles", 6+1-3-3-F(1, 10) == F(9, 10))


def recurrence():
    # Measure the winding rates in base two. Compare the iterated inhomogeneous
    # recursion with its sum, including a nonzero discrepancy at the birth.
    for q in range(1, 7):
        rate = [64*3**j for j in range(q+1)]
        step = [2**(j+1) for j in range(q+1)]
        scale = [prod(step[:j]) for j in range(q+1)]
        for power in (1, 4, 7):
            k = [F(x, scale[-1])**power for x in scale]
            b = [x**power for x in step]
            cost = [F(1, 2**n) for n in rate]
            d = [0]*q + [k[q]*cost[q]]
            for j in reversed(range(q)):
                d[j] = b[j]*(d[j+1]+cost[j]*k[j+1])
                source = sum(cost[i]*prod(b[j:i+1])**2 for i in range(j, q))
                terminal = cost[q]*prod(b[j:q])**2
                check("whole difference", d[j] == k[j]*(source+terminal))
                check("winding tail", d[j] <= k[j]*F(1, 2**(rate[j]//2)))
                check("geometric rates", 2*sum(rate[j:]) <= 3*rate[-1])
            scalars = sum(scale[j]**4*d[j] for j in range(q+1))
            check("scalar carry", scalars <= k[0])
            # Dropping the tuned factor in the first winding error leaves no
            # such estimate uniformly as the depth increases.
            if power == 7 and q == 6:
                check("untuned source fails", b[0]*cost[0] > k[0])
    # Compare two subtractions for a common bare log partition function.
    for side, smaller, n1, n2 in product((9, 27, 81), (1, 3, 9), (3, 9), (9, 81)):
        volume = (side*n1)**4, (side*n2)**4
        scalar = [10**20-3*volume[0], 10**20+7*volume[1]]
        smaller_scalar = [F(x*smaller**4, side**4) for x in scalar]
        check("fixed physical volume", smaller_scalar[1]-smaller_scalar[0] ==
              3*(smaller*n1)**4+7*(smaller*n2)**4)
    # Mixed words. Center at A on both sides and retain its empty-word term.
    for x, y, n, w, u, v in product((-3, 0, 2), repeat=6):
        # x,y are the two A means. u,v are independent P mixed moments.
        total = u+v+n*w
        check("common number", total-(x+y+n)*w-(v-y*w) == u-x*w)


def charge():
    inverse, forward = [[1, 0], [0, 1]], [[1, 0], [0, 1]]
    norm = 1
    for i in range(1, 10):
        a, b = 27+i, F(1, 3**i)
        m = [[a, b], [b, a]]
        inv = [[v/(a*a-b*b) for v in row] for row in [[a, -b], [-b, a]]]
        inverse = mul(inv, inverse)
        forward = mul(forward, m)
        norm *= F(27, a+b)
        marked = mul(inverse, mul(forward, [[-norm], [0]]))
        check("finite chirality", marked == [[-norm], [0]])
        check("wrong reference", inverse[1][0] != 0)
    # A spin flip and charge-four action leave the first two coordinates
    # invariant. On the invariant plane q has image coordinate 2 and
    # kernel coordinate 1. The latter is the image of an odd primitive.
    for n in range(1, 19):
        small = F(1, 2**(9*n))
        d = [2**(30*n), 3*small, 5*n, -3*n, 7]
        orbit = []
        for spin, charge_power in product((1, -1), range(4)):
            x, y = d[3:]
            for _ in range(charge_power):
                x, y = -y, x
            orbit.append([*d[:2], spin*d[2], x, y])
        av = [F(sum(row), len(orbit)) for row in zip(*orbit)]
        check("finite average", av == [d[0], 3*small, 0, 0, 0])
        for probe in ([0, 1, 2, 3, 5], [0, -5, -3, 2, 1]):
            mean = lambda v: sum(i*j for i, j in zip(probe, v))
            check("exact mean", mean([d[0], 0, 0, 0, 0]) == 0)
            check("averaged mean", mean(av) == sum(map(mean, orbit))/len(orbit))
            check("quotient error", abs(mean(av)) <= 15*small)
        check("unprojected mean fails", abs(mean(d)) > 15*small)


if __name__ == "__main__":
    for test in (pins, graph, pairing, powers, recurrence, charge):
        test()
    print(f"{sum(COUNT.values())} finite checks across {len(COUNT)} groups")
    print(f"{COUNT['input']} blobs, {COUNT['conjugation']} words, "
          f"{COUNT['polarization']} profile pairs")
    print("Arithmetic only. No verification of uniform estimates or of the mass gap.")
