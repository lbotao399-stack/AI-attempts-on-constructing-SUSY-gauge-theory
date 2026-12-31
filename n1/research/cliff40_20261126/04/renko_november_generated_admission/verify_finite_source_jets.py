"""Exact finite algebra/geometry checks for finite-source ordered jets.

Run: python -I -B outputs/verify_finite_source_jets.py
Only the Python standard library and integer/Fraction arithmetic are used.
The rational mixtures below are algebra fixtures, NOT physical Haar measures.
No analytic theorem, physical receipt, infinite-volume bound, or Lean proof is
certified by this finite script.  No output files are written by the script.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial


COUNTS = {}


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    COUNTS[name] = COUNTS.get(name, 0) + 1


def add(*polys):
    out = {}
    for poly in polys:
        for mask, value in poly.items():
            out[mask] = out.get(mask, Q(0)) + value
    return {mask: value for mask, value in out.items() if value}


def scale(poly, scalar):
    return {mask: value * scalar for mask, value in poly.items() if value * scalar}


def exterior_sign(left, right):
    if left & right:
        return 0
    inversions = sum((right & ((1 << i) - 1)).bit_count()
                     for i in range(left.bit_length()) if left & (1 << i))
    return -1 if inversions % 2 else 1


def multiply(left, right):
    out = {}
    for a, x in left.items():
        for b, y in right.items():
            sign = exterior_sign(a, b)
            if sign:
                out[a | b] = out.get(a | b, Q(0)) + sign * x * y
    return {mask: value for mask, value in out.items() if value}


ONE = {0: Q(1)}


def exp_nilpotent(poly, nvars):
    assert not poly.get(0)
    out, power = ONE, ONE
    for k in range(1, nvars + 1):
        power = multiply(power, poly)
        if not power:
            return out
        out = add(out, scale(power, Q(1, factorial(k))))
    assert not multiply(power, poly)
    return out


def log_unit(poly, nvars):
    assert poly.get(0) == 1
    nilpotent = add(poly, scale(ONE, -1))
    out, power = {}, ONE
    for k in range(1, nvars + 1):
        power = multiply(power, nilpotent)
        if not power:
            return out
        out = add(out, scale(power, Q((-1) ** (k + 1), k)))
    assert not multiply(power, nilpotent)
    return out


def left_derivative(poly, index):
    bit = 1 << index
    out = {}
    for mask, coefficient in poly.items():
        if mask & bit:
            sign = -1 if (mask & (bit - 1)).bit_count() % 2 else 1
            out[mask ^ bit] = coefficient * sign
    return out


def ordered_derivative(poly, order):
    """D_i1 ... D_ir: the rightmost derivative acts first."""
    for index in reversed(order):
        poly = left_derivative(poly, index)
    return poly


def weighted_norm(poly, radii):
    result = Q(0)
    for mask, coefficient in poly.items():
        weight = Q(1)
        for i, radius in enumerate(radii):
            if mask & (1 << i):
                weight *= radius
        result += abs(coefficient) * weight
    return result


def absorption_checks():
    for A, s, M in product((Q(1), Q(3, 2), Q(2), Q(3)),
                           (Q(1), Q(3, 4), Q(1, 2), Q(1, 5)), range(9)):
        for R, n, k1, k2 in product((A * A, A * A + 1, 2 * A * A),
                                    range(13), range(M + 1), range(M // 2 + 1)):
            m = k1 + 2 * k2
            if m > M:
                continue
            d = 2 * n + 2 * k1 + 2 * k2
            check("grade identity/degree bound", d <= 2 * n + 2 * m)
            check("finite-source absorption", A ** d <= R ** n * s ** m * (A * A / s) ** M)

    negative_R = []
    for R in (Q(1), Q(2), Q(3), Q(15, 4)):
        A, s, M, n = Q(2), Q(1, 2), 4, 0
        while A ** (2 * n) <= R ** n * (A * A / s) ** M:
            n += 1
        check("negative control R<A^2", A ** (2 * n) > R ** n * (A * A / s) ** M)
        negative_R.append((str(R), n))
    for m in range(4, 17):
        check("negative control missing source cap", Q(2) ** (2 * m) > Q(1, 2) ** m * Q(8) ** 3)
    check("negative control missing A>=1", Q(1) > Q(1, 2) ** 2)
    print("R<A^2 witnesses (A=2,s=1/2,M=4,m=0):", negative_R)
    print("No-cap ratio for n=k2=0,k1=m,A=2,s=1/2 is 8^m; fixed-cap M=3 fails for m=4..16.")


def quadratic_fixture(seed, state, nvars=8):
    return {(1 << i) | (1 << j): Q(((seed + 3) * (i + 2) + (state + 1) * (j + 4)
                                         + (i + 1) * (j + state + 1)) % 13 - 6,
                                        2 + ((seed + i + 2 * j + state) % 5))
            for i, j in combinations(range(nvars), 2)
            if ((seed + 3) * (i + 2) + (state + 1) * (j + 4)
                + (i + 1) * (j + state + 1)) % 13 - 6}


def mean(polys, raw_weights):
    denominator = sum(raw_weights, Q(0))
    assert denominator
    numerator = add(*(scale(poly, weight) for poly, weight in zip(polys, raw_weights)))
    return scale(numerator, 1 / denominator)


def exterior_checks():
    nvars = 8
    radii = tuple(Q(i + 2, i + 3) for i in range(nvars))
    check("left derivative sign convention D0D1", ordered_derivative({3: Q(1)}, (0, 1)) == {0: Q(-1)})
    check("left derivative sign convention D1D0", ordered_derivative({3: Q(1)}, (1, 0)) == ONE)
    for a, b, index in product(range(16), range(16), range(4)):
        left, right = {a: Q(1)}, {b: Q(1)}
        expected = add(multiply(left_derivative(left, index), right),
                       scale(multiply(left, left_derivative(right, index)), (-1) ** a.bit_count()))
        check("left derivative graded Leibniz", left_derivative(multiply(left, right), index) == expected)
    weights_list = ((Q(1), Q(2), Q(3)), (Q(-1), Q(2), Q(3)))
    logs = []
    for seed in range(8):
        exponents = [quadratic_fixture(seed, state) for state in range(3)]
        exponentials = [exp_nilpotent(poly, nvars) for poly in exponents]
        for raw_weights in weights_list:
            physical_denominator_fixture = sum(raw_weights, Q(0))
            unnormalized = add(*(scale(poly, w) for poly, w in zip(exponentials, raw_weights)))
            Z = mean(exponentials, raw_weights)
            L = log_unit(Z, nvars)
            logs.append(L)
            check("original algebra-fixture denominator retained", scale(Z, physical_denominator_fixture) == unnormalized)
            check("normalized scalar body is one", Z.get(0) == 1 and not L.get(0))
            check("exp/log exact inverse", exp_nilpotent(L, nvars) == Z)
            reference = {(1 << 0) | (1 << 1): Q(seed + 1, 7),
                         (1 << 2) | (1 << 3): Q(2 - seed, 9)}
            centered = [add(poly, scale(reference, -1)) for poly in exponents]
            centered_Z = mean([exp_nilpotent(poly, nvars) for poly in centered], raw_weights)
            check("complete reference factorization", multiply(exp_nilpotent(reference, nvars), centered_Z) == Z)
            check("complete reference log subtraction", add(reference, log_unit(centered_Z, nvars)) == L)
            average_A = mean(exponents, raw_weights)
            average_A2 = mean([multiply(poly, poly) for poly in exponents], raw_weights)
            quartic = scale(add(average_A2, scale(multiply(average_A, average_A), -1)), Q(1, 2))
            for indices in combinations(range(nvars), 4):
                i, j, k, ell = indices
                mask = sum(1 << index for index in indices)
                covariances = Q(0)
                for a, b, c, d, sign in ((i, j, k, ell, 1), (i, k, j, ell, -1), (i, ell, j, k, 1)):
                    ab, cd = (1 << a) | (1 << b), (1 << c) | (1 << d)
                    ab_mean = sum(w * poly.get(ab, Q(0)) for poly, w in zip(exponents, raw_weights)) / physical_denominator_fixture
                    cd_mean = sum(w * poly.get(cd, Q(0)) for poly, w in zip(exponents, raw_weights)) / physical_denominator_fixture
                    paired_mean = sum(w * poly.get(ab, Q(0)) * poly.get(cd, Q(0))
                                      for poly, w in zip(exponents, raw_weights)) / physical_denominator_fixture
                    covariances += sign * (paired_mean - ab_mean * cd_mean)
                check("all three quartic contact matchings", L.get(mask, Q(0)) == quartic.get(mask, Q(0)) == covariances)
                check("ordered quartic contact extraction", ordered_derivative(L, tuple(reversed(indices))).get(0, Q(0)) == covariances)
            for i, j in product(range(nvars), repeat=2):
                check("left Grassmann anticommutation", not add(ordered_derivative(L, (i, j)), ordered_derivative(L, (j, i))))
            for i in range(nvars):
                check("left Grassmann repeated derivative zero", not ordered_derivative(L, (i, i)))

    # Exhaust all orders, including repeats, through order four for two full logs.
    for L in logs[:2]:
        original_norm = weighted_norm(L, radii)
        for r in range(5):
            for order in product(range(nvars), repeat=r):
                contraction = Q(1)
                for i in order:
                    contraction /= radii[i]
                derived = ordered_derivative(L, order)
                check("original-radius ordered contraction, no factorial", weighted_norm(derived, radii) <= contraction * original_norm)
                if len(set(order)) < len(order):
                    check("all repeated ordered words vanish", not derived)

    monomial = {15: Q(1)}
    contraction = Q(1)
    for i in range(4):
        contraction /= radii[i]
    for order in permutations(range(4)):
        derived_norm = weighted_norm(ordered_derivative(monomial, order), radii)
        check("factorial-free contraction attained", derived_norm == contraction * weighted_norm(monomial, radii) == 1)
        check("negative control invalid derivative 1/r!", derived_norm > contraction * weighted_norm(monomial, radii) / factorial(4))

    # Shared sign is an algebraic surrogate ONLY: averaging and log do not commute.
    a, b = {3: Q(1)}, {12: Q(1)}
    joint = mean([exp_nilpotent(add(a, b), 4), exp_nilpotent(scale(add(a, b), -1), 4)], (Q(1), Q(1)))
    log_after_joint = log_unit(joint, 4)
    check("negative control project after log", log_after_joint == {15: Q(1)})
    check("negative control discard source-pair contact", log_after_joint != {})

    # Full source-degree census: chi0..3, eta4..7; pair type determines each grade.
    pairs = list(combinations(range(nvars), 2))
    for length in range(5):
        for selected in combinations(pairs, length):
            used = [i for pair in selected for i in pair]
            if len(set(used)) != len(used):
                continue
            n = sum(j < 4 for i, j in selected)
            k1 = sum(i < 4 <= j for i, j in selected)
            k2 = sum(i >= 4 for i, j in selected)
            dchi, deta = sum(i < 4 for i in used), sum(i >= 4 for i in used)
            check("actual exterior pair grade census", dchi == 2 * n + k1 and deta == k1 + 2 * k2)


# Two commuting square-zero bookkeeping variables extract exactly the t*u jet.
# They are not physical nilpotent gauge directions: terms of degree >1 in either
# variable cannot contribute to the one derivative in each variable at zero.
def jadd(*jets):
    out = {}
    for jet in jets:
        for powers, value in jet.items():
            out[powers] = out.get(powers, Q(0)) + value
    return {powers: value for powers, value in out.items() if value}


def jscale(jet, scalar):
    return {powers: value * scalar for powers, value in jet.items() if value * scalar}


def jmul(left, right):
    out = {}
    for (a, b), x in left.items():
        for (c, d), y in right.items():
            if a + c <= 1 and b + d <= 1:
                key = (a + c, b + d)
                out[key] = out.get(key, Q(0)) + x * y
    return {powers: value for powers, value in out.items() if value}


JONE = {(0, 0): Q(1)}


def jinverse(jet):
    body = jet[(0, 0)]
    q = jadd(jscale(jet, 1 / body), jscale(JONE, -1))
    return jscale(jadd(JONE, jscale(q, -1), jmul(q, q)), 1 / body)


def matmul(left, right):
    return [[jadd(*(jmul(left[i][k], right[k][j]) for k in range(2)))
             for j in range(2)] for i in range(2)]


def gauge_order_checks():
    tx = [[JONE, {(1, 0): Q(1)}], [{}, JONE]]
    uy = [[JONE, {}], [{(0, 1): Q(1)}, JONE]]
    forward, reverse = matmul(tx, uy), matmul(uy, tx)
    check("noncommuting gauge ordered raw coefficient", forward[0][0].get((1, 1)) == 1 and reverse[0][0].get((1, 1), 0) == 0)
    normalized = []
    for U in (forward, reverse):
        denominator = jadd(jscale(JONE, 2), U[0][0], U[0][1], jscale(U[1][0], 2))
        quotient = jmul(U[0][0], jinverse(denominator))
        normalized.append(quotient)
        check("gauge jet exact original denominator", jmul(denominator, quotient) == U[0][0])
        # P(t,u,theta) = 1 + f(t,u)theta0theta1 + theta2theta3.
        # Check all mixed contractions separately at every retained gauge jet.
        for powers in product(range(2), repeat=2):
            poly = {3: quotient[powers]} if powers in quotient else {}
            if powers == (0, 0):
                poly = add(poly, {0: Q(1), 12: Q(1)})
            for order in product(range(4), repeat=2):
                expected = ordered_derivative(poly, order)
                before_gauge_extraction = {}
                for mask in (0, 3, 12):
                    coefficient_jet = quotient if mask == 3 else JONE
                    if mask != 3 and powers != (0, 0):
                        continue
                    value = coefficient_jet.get(powers, Q(0))
                    before_gauge_extraction = add(before_gauge_extraction, ordered_derivative({mask: value} if value else {}, order))
                check("ordered mixed gauge/Grassmann coefficient", expected == before_gauge_extraction)
    check("negative control commuting gauge order", normalized[0].get((1, 1), Q(0)) != normalized[1].get((1, 1), Q(0)))
    print("Ordered normalized gauge t*u coefficients:", normalized[0][(1, 1)], normalized[1][(1, 1)])


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def unit(axis):
    return tuple(int(i == axis) for i in range(4))


def distance(x, y):
    return max(abs(a - b) for a, b in zip(x, y))


def plaquette(x, i, j):
    xi, xj, xij = plus(x, unit(i)), plus(x, unit(j)), plus(plus(x, unit(i)), unit(j))
    # Each oriented edge is kept, including inverse edges; not just endpoints.
    return ((x, xi), (xi, xij), (xij, xj), (xj, x))


def frame_edges(x):
    return set(plaquette(x, 0, 1)) | set(plaquette(x, 1, 2))


def frame_vertices(x):
    return {v for edge in frame_edges(x) for v in edge}


def diameter(points, metric=distance):
    return max((metric(x, y) for x, y in combinations(points, 2)), default=0)


def geometry_checks():
    origin = (0, 0, 0, 0)
    centers = list(product(range(-1, 2), repeat=4))
    for x in centers:
        vertices = frame_vertices(x)
        check("two complete positive plaquette stencils", len(frame_edges(x)) == 8 and len(vertices) == 6)
        check("frame stencil halo one", all(distance(x, v) <= 1 for v in vertices))
        for axis in range(4):
            y = plus(x, unit(axis))
            full_read = frame_vertices(x) | frame_vertices(y) | {x, y}
            # This tests inclusion in the original score ball, not replacement.
            for score_radius in (2, 3, 5):
                original_score_ball = {plus(x, delta) for delta in product(range(-score_radius, score_radius + 1), repeat=4)}
                check("score full ball retained", len(original_score_ball) == (2 * score_radius + 1) ** 4)
                check("score internal frame read closure", full_read <= original_score_ball)

    supports = [set((origin,)), {origin, (2, -1, 0, 1)},
                set(product(range(2), repeat=4)),
                {(i, i % 2, -i, 1) for i in range(5)}]
    for Y in supports:
        for slots in (set(), {min(Y)}, set(Y)):
            enlarged = Y | {v for x in slots for v in frame_vertices(x)}
            check("original complete support retained", Y <= enlarged)
            check("external full support halo one", all(any(distance(v, x) <= 1 for x in Y) for v in enlarged))
            check("complete support diameter plus two", diameter(enlarged) <= diameter(Y) + 2)
            # One radius-B ball centered at each active site covers its complete
            # stencil and intersects Y there. This is a cover extension witness;
            # we do not claim to solve the minimal-cover optimization problem.
            for B in (1, 2, 3):
                check("one extra B-ball per rotating site", all(x in Y and all(distance(x, v) <= B for v in frame_vertices(x)) for x in slots))
            for hit in enlarged:
                reverse_roots = {plus(hit, delta) for delta in product(range(-1, 2), repeat=4)}
                check("reverse-root count exactly 81 on Z^4", len(reverse_roots) == 81)
                check("new hit has an old reverse root", bool(reverse_roots & Y))

    for period in (2, 3, 4, 5):
        def periodic(x):
            return tuple(a % period for a in x)

        def torus_distance(x, y):
            return max(min(abs(a - b), period - abs(a - b)) for a, b in zip(x, y))

        all_sites = set(product(range(period), repeat=4))
        for hit in all_sites:
            reverse = {periodic(plus(hit, delta)) for delta in product(range(-1, 2), repeat=4)}
            check("periodic reverse-root count at most 81", len(reverse) <= 81)
        for Y in supports:
            torus_Y = {periodic(x) for x in Y}
            enlarged = torus_Y | {periodic(v) for x in torus_Y for v in frame_vertices(x)}
            check("periodic complete support diameter plus two", diameter(enlarged, torus_distance) <= diameter(torus_Y, torus_distance) + 2)
    print("Geometry uses axes (1,2),(2,3) in four dimensions; all 8 directed face edges retained.")
    print("Finite score radii 2,3,5 test geometry only, not the physical R_S=J+6+40B receipt.")


def main():
    print("Finite-source ordered-jet exact verifier")
    print("Arithmetic: integers/Fraction only. Mixtures: algebra fixtures, not Haar or a physical measure.")
    absorption_checks()
    exterior_checks()
    gauge_order_checks()
    geometry_checks()
    print("\nCoverage (each number is a successfully checked assertion):")
    for name, count in COUNTS.items():
        print(f"  {name}: {count}")
    print(f"TOTAL: {sum(COUNTS.values())} exact finite assertions; PASS")
    print("Scope: no Lean; no integration, physical chart receipt, analytic tube, infinite-volume or continuum theorem tested.")


if __name__ == "__main__":
    main()
