"""Exact finite algebra checks for the finite-source budget.

Only Python's standard library is used.  Rational mixtures below are algebraic
fixtures, not samples or evaluations of the physical tagged Haar posterior.
Their positive real reweights do not verify complex Radon--Nikodym reweights.
Run: python -I -B outputs/verify_local_source_budget.py
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def add(a, b):
    result = dict(a)
    for mask, value in b.items():
        result[mask] = result.get(mask, F(0)) + value
        if not result[mask]:
            del result[mask]
    return result


def scale(a, value):
    return {mask: coefficient * value for mask, coefficient in a.items()
            if coefficient * value}


def mul(a, b):
    result = {}
    for left, lv in a.items():
        for right, rv in b.items():
            if left & right:
                continue
            inversions, bits = 0, left
            while bits:
                bit = bits & -bits
                inversions += (right & (bit - 1)).bit_count()
                bits -= bit
            mask = left | right
            term = lv * rv * (-1 if inversions % 2 else 1)
            result[mask] = result.get(mask, F(0)) + term
    return {mask: value for mask, value in result.items() if value}


def nilpotent_exp(a, n):
    require(0 not in a, "exp argument has zero scalar coefficient")
    result, power = {0: F(1)}, {0: F(1)}
    for degree in range(1, n + 1):
        power = mul(power, a)
        if not power:
            break
        result = add(result, scale(power, F(1, factorial(degree))))
    return result


def normalized_log(a, n):
    require(a.get(0) == 1, "log uses normalized scalar coefficient one")
    p = add(a, {0: F(-1)})
    result, power = {}, {0: F(1)}
    for degree in range(1, n + 1):
        power = mul(power, p)
        if not power:
            break
        result = add(result, scale(power, F((-1) ** (degree + 1), degree)))
    return result


def quadratic(matrix):
    return {(1 << i) | (1 << j): matrix[i][j]
            for i in range(len(matrix)) for j in range(i + 1, len(matrix))
            if matrix[i][j]}


def skew_matrix(n, entries):
    matrix = [[F(0) for _ in range(n)] for _ in range(n)]
    for i, j, value in entries:
        matrix[i][j], matrix[j][i] = F(value), -F(value)
    return matrix


def pfaffian(matrix, indices):
    @lru_cache(None)
    def recur(slots):
        if not slots:
            return F(1)
        return sum(((-1) ** (j + 1) * matrix[slots[0]][slots[j]]
                    * recur(slots[1:j] + slots[j + 1:])
                    for j in range(1, len(slots))), F(0))
    return recur(tuple(indices))


def mask_indices(mask, n):
    return tuple(i for i in range(n) if mask & (1 << i))


def row_bound(matrix):
    return max(sum(map(abs, row), F(0)) for row in matrix)


def elementary(weights, degree):
    values = [F(1)] + [F(0)] * degree
    for weight in weights:
        for k in range(degree, 0, -1):
            values[k] += weight * values[k - 1]
    return values[degree]


def weighted_norm(a, radii):
    total = F(0)
    for mask, value in a.items():
        weight = F(1)
        for i in mask_indices(mask, len(radii)):
            weight *= radii[i]
        total += abs(value) * weight
    return total


def source_majorant(b, radii):
    return sum((b ** r * elementary(radii, 2 * r)
                for r in range(1, len(radii) // 2 + 1)), F(0))


def log_majorant(a, k):
    return sum((a ** j / j for j in range(1, k + 1)), F(0))


def log_lipschitz(a, k):
    return sum((a ** (j - 1) for j in range(1, k + 1)), F(0))


@lru_cache(None)
def even_partitions(n, k):
    """Choose the even block containing the first element, then recurse."""
    if n == 0:
        return int(k == 0)
    if k <= 0:
        return 0
    return sum(comb(n - 1, j - 1) * even_partitions(n - j, k - 1)
               for j in range(2, n + 1, 2))


def connected_coefficient_majorant(r, c):
    return sum((factorial(k - 1) * F(c) ** k * even_partitions(2 * r, k)
                for k in range(1, r + 1)), F(0))


def connected_coefficient_derivative(r, c):
    return sum((factorial(k) * F(c) ** (k - 1) * even_partitions(2 * r, k)
                for k in range(1, r + 1)), F(0))


def polynomial_mul(a, b, degree):
    result = [F(0)] * (degree + 1)
    for i, av in enumerate(a):
        for j, bv in enumerate(b[:degree + 1 - i]):
            result[i + j] += av * bv
    return result


def egf_connected_coefficients(degree, c):
    """Coefficients of -log(1-c(cosh(x)-1)), via formal polynomials."""
    z = [F(0)] * (degree + 1)
    for j in range(2, degree + 1, 2):
        z[j] = F(c, factorial(j))
    power = [F(1)] + [F(0)] * degree
    result = [F(0)] * (degree + 1)
    for j in range(1, degree // 2 + 1):
        power = polynomial_mul(power, z, degree)
        result = [a + b / j for a, b in zip(result, power)]
    return result


def egf_connected_derivative_coefficients(degree, c):
    """Independent geometric-series EGF: (cosh(x)-1)/(1-c(cosh(x)-1))."""
    z = [F(0)] * (degree + 1)
    for j in range(2, degree + 1, 2):
        z[j] = F(1, factorial(j))
    power = [F(1)] + [F(0)] * degree
    result = [F(0)] * (degree + 1)
    for j in range(1, degree // 2 + 1):
        power = polynomial_mul(power, z, degree)
        result = [a + F(c) ** (j - 1) * b for a, b in zip(result, power)]
    return result


def normalized_mixture(gaussians, weights):
    numerator = {}
    for gaussian, weight in zip(gaussians, weights):
        numerator = add(numerator, scale(gaussian, weight))
    denominator = sum(weights, F(0))
    require(denominator > 0, "positive scalar denominator")
    require(numerator.get(0) == denominator,
            "scalar denominator is from the SAME weighted numerator")
    return scale(numerator, 1 / denominator), numerator, denominator


def check_fixture(name, matrices, weights, radii, eta_slots):
    n, k = len(radii), len(radii) // 2
    gaussians = [nilpotent_exp(quadratic(matrix), n) for matrix in matrices]
    b = max(map(row_bound, matrices))
    aw = source_majorant(b, radii)
    for matrix, gaussian in zip(matrices, gaussians):
        state_b = row_bound(matrix)
        # |B| is symmetric, hence ||B||_2 <= sqrt(||B||_1 ||B||_inf) = b.
        require(all(abs(matrix[i][j]) == abs(matrix[j][i])
                    for i in range(n) for j in range(n)), "absolute skew symmetry")
        for size in range(0, n + 1, 2):
            for slots in combinations(range(n), size):
                mask = sum(1 << i for i in slots)
                pf = pfaffian(matrix, slots)
                require(gaussian.get(mask, F(0)) == pf, "Gaussian coefficient = Pfaffian")
                require(abs(pf) <= state_b ** (size // 2), "Pfaffian row-bound estimate")
    moment, _, _ = normalized_mixture(gaussians, weights)
    p = add(moment, {0: F(-1)})
    connected = normalized_log(moment, n)
    require(nilpotent_exp(connected, n) == moment, "exp(log(moment)) = moment")
    require(weighted_norm(p, radii) <= aw, "moment positive-degree norm <= A_w")
    require(weighted_norm(connected, radii) <= log_majorant(aw, k), "finite log norm bound")
    for mask, coefficient in connected.items():
        r = mask.bit_count() // 2
        require(abs(coefficient) <= b ** r * connected_coefficient_majorant(r, 1),
                "connected coefficient obeys even-partition bound")
    require(moment.get((1 << n) - 1, 0) != 0, "full saturation in raw moment")
    require(connected.get((1 << n) - 1, 0) != 0, "full saturation in connected log")
    if eta_slots < n:
        eta = (1 << eta_slots) - 1
        require(any(mask.bit_count() == 2 and mask & eta == mask for mask in p), "eta-eta retained")
        require(any(mask.bit_count() == 2 and mask & eta and mask & ~eta for mask in p), "eta-chi retained")
        require(any(mask.bit_count() == 2 and not mask & eta for mask in p), "chi-chi retained")
    average_quadratic = {}
    for matrix, weight in zip(matrices, weights):
        average_quadratic = add(average_quadratic, scale(quadratic(matrix), weight / sum(weights)))
    require(moment != nilpotent_exp(average_quadratic, n), "negative control: E exp != exp E")
    require(connected != {mask: value for mask, value in connected.items()
                          if mask.bit_count() <= 2}, "negative control: quadratic log truncation fails")

    delta = F(1, 5)
    factors = [F(6, 5), F(9, 10), F(21, 20)]
    require(all(abs(factor - 1) <= delta for factor in factors), "relative reweight envelope")
    new_weights = [weight * factor for weight, factor in zip(weights, factors)]
    new_moment, new_numerator, new_denominator = normalized_mixture(gaussians, new_weights)
    old_denominator = sum(weights)
    require(new_denominator != old_denominator, "nontrivial changed scalar denominator")
    wrong = scale(new_numerator, 1 / old_denominator)
    require(wrong.get(0) != 1 and wrong != new_moment,
            "negative control: reusing old denominator fails")
    p_new = add(new_moment, {0: F(-1)})
    moment_difference = weighted_norm(add(p_new, scale(p, -1)), radii)
    require(moment_difference <= 2 * delta / (1 - delta) * aw,
            "positive reweight difference <= 2 delta A_w/(1-delta)")
    new_connected = normalized_log(new_moment, n)
    log_difference = weighted_norm(add(new_connected, scale(connected, -1)), radii)
    size = max(weighted_norm(p, radii), weighted_norm(p_new, radii))
    require(log_difference <= log_lipschitz(size, k) * moment_difference,
            "finite nilpotent log Lipschitz bound")
    d, c = 2 * delta / (1 - delta), (1 + delta) / (1 - delta)
    for mask in p.keys() | p_new.keys() | connected.keys() | new_connected.keys():
        r = mask.bit_count() // 2
        moment_coefficient_difference = abs(p_new.get(mask, F(0)) - p.get(mask, F(0)))
        log_coefficient_difference = abs(new_connected.get(mask, F(0)) - connected.get(mask, F(0)))
        require(moment_coefficient_difference <= d * b ** r,
                "reweighted moment coefficient difference <= d b^r")
        derivative_bound = d * b ** r * connected_coefficient_derivative(r, c)
        require(log_coefficient_difference <= derivative_bound,
                "calibrated log coefficient difference <= d b^r c'_2r(c)")
    print(f"PASS {name}: {n} coordinates, {len(matrices)} positive rational states; "
          f"full saturation, exp/log, Pfaffians, A_w, reweight, "
          "coefficient calibration and negative controls.")


def check_combinatorics():
    for c in (1, 2, 3):
        egf = egf_connected_coefficients(12, c)
        derivative_egf = egf_connected_derivative_coefficients(12, c)
        for r in range(1, 7):
            coefficient = connected_coefficient_majorant(r, c)
            require(coefficient == factorial(2 * r) * egf[2 * r], "even partitions = EGF")
            derivative = connected_coefficient_derivative(r, c)
            require(derivative == factorial(2 * r) * derivative_egf[2 * r],
                    "even partition derivative = independent geometric-series EGF")
            if c == 3:
                require(coefficient <= factorial(2 * r) * 4 ** r, "c=3 factorial-exponential bound")
                require(derivative <= factorial(2 * r) * 4 ** r,
                        "derivative at c=3 factorial-exponential bound")
    require(connected_coefficient_majorant(1, 1) == 1, "c2 = 1")
    require(connected_coefficient_majorant(2, 1) == 4, "c4 = 4")
    require(connected_coefficient_derivative(1, 3) == 1, "c'_2(3) = 1")
    require(connected_coefficient_derivative(2, 3) == 19, "c'_4(3) = 19")
    print("PASS even partitions: recurrence independently matches formal "
          "-log(1-c(cosh(x)-1)) for r=1..6, c=1,2,3; c=3 bound checked.")
    print("PASS even partition derivatives: independent EGF "
          "(cosh(x)-1)/(1-c(cosh(x)-1)) for r=1..6, c=1,2,3; c'_2r(3) bound checked.")


def qmul(a, b):
    w, x, y, z = a
    v, i, j, k = b
    return (w*v-x*i-y*j-z*k, w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i, w*k+x*j-y*i+z*v)


def qinv(a):
    return (a[0], -a[1], -a[2], -a[3])


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def check_quaternion_patch():
    identity, origin = (F(1), F(0), F(0), F(0)), (0, 0, 0, 0)
    for r in (F(1, 64), F(1, 32), F(1, 16)):
        c, s = (1-r*r)/(1+r*r), 2*r/(1+r*r)
        qi, qj = (c, s, F(0), F(0)), (c, F(0), s, F(0))
        require(c*c+s*s == 1, "unit quaternion")

        def link(point, direction):
            return qi if point == origin and direction == 0 else (
                qj if point == origin and direction == 1 else identity)

        def shift(point, direction):
            return tuple(value + (i == direction) for i, value in enumerate(point))

        def plaquette(point, mu, nu):
            return qmul(qmul(qmul(link(point, mu), link(shift(point, mu), nu)),
                              qinv(link(shift(point, nu), mu))), qinv(link(point, nu)))

        p12, p13, p23 = (plaquette(origin, 0, 1), plaquette(origin, 0, 2), plaquette(origin, 1, 2))
        require(p12 == qmul(qi, qinv(qj)) and p13 == qi and p23 == qj,
                "outgoing-link patch plaquettes")
        frame_cross = cross(p12[1:], p23[1:])
        require(frame_cross == (s**3, F(0), c*s*s), "original two-plaquette cross product")
        require(sum(v*v for v in frame_cross) == s**4 > 0, "strictly nondegenerate local frame")
        affected = [plaquette(point, mu, nu) for point in product((-1, 0), repeat=4)
                    for mu, nu in combinations(range(4), 2)
                    if plaquette(point, mu, nu) != identity]
        require(len(affected) == 11, "all affected positive plaquettes enumerated")
        prices = [1-q[0] for q in affected]
        require(all(0 < price <= 4*r*r for price in prices), "individual trace-price <= 4r^2")
        require(sum(prices) == 10*(1-c)+(1-c*c) <= 24*r*r, "total trace-price <= 24r^2")
        for q in affected:
            chord_squared = sum((a-b)**2 for a, b in zip(q, identity))
            require(chord_squared == 2*(1-q[0]), "unit quaternion chord-price identity")
    print("PASS nonflat quaternion patch: 11 affected positive plaquettes, "
          "original frame cross squared=s^4>0, total trace-price<=24r^2.")


def check_grade_and_cold_bounds():
    for a, s, m_max, n in product((F(1), F(3, 2), F(6)),
                                 (F(1), F(1, 3), F(2, 5)), (0, 1, 6, 12), range(7)):
        radius = a*a
        for m in range(m_max + 1):
            for d in (0, n+m, 2*n+2*m):
                require(a**d <= radius**n * s**m * (a*a/s)**m_max,
                        "old R=A^2 finite-source degree absorption")
    require(F(2)**(2*3) > F(3)**3, "negative control: R<A^2 without source reserve")
    require((F(1, 2))**(-7) > (F(1, 2))**(-6), "negative control: exceeding finite source cap")
    for degree, x in product(range(13), (F(0), F(1, 8), F(1), F(7, 3), F(10))):
        finite_exp = sum((x**j / factorial(j) for j in range(degree+1)), F(0))
        upper = (degree+1)*(1+x)**degree
        require(finite_exp <= upper, "cold finite exponential polynomial bound")
        if degree:
            require(log_majorant(x, degree) <= degree*(1+x)**degree,
                    "finite nilpotent log polynomial bound")
    print("PASS old grade absorption at R=A^2 and finite cold polynomial bounds; "
          "all comparisons are rational (no floating logarithms).")


def main():
    print("Exact finite verification; Python standard library Fraction arithmetic.")
    print("Scope: finite algebra and explicit link geometry only; "
          "NO physical tagged Haar/posterior evaluation or Lean compilation claim.")
    print("Reweight scope: positive real rational fixtures only; "
          "NO complex Radon--Nikodym reweight verification.")
    weights = [F(2), F(3), F(5)]
    eta_matrices = [skew_matrix(12, ((2*j, 2*j+1, F(2+j+2*state, 3+j+state))
                                    for j in range(6))) for state in range(3)]
    check_fixture("full canonical eta", eta_matrices, weights,
                  [F(1+i % 3, 4) for i in range(12)], 12)
    mixed_matrices = [skew_matrix(8, ((i, j, F((i+2)*(j+1)+state*(i+j+1), 17+state)
                                      * (-1 if (i+j+state) % 3 == 0 else 1))
                                     for i in range(8) for j in range(i+1, 8)))
                      for state in range(3)]
    check_fixture("joint 4 eta + 4 chi", mixed_matrices, weights,
                  [F(1+i % 2, 5) for i in range(8)], 4)
    check_combinatorics()
    check_quaternion_patch()
    check_grade_and_cold_bounds()
    print("ALL CHECKS PASSED. Finite checks support the stated algebraic identities "
          "and inequalities; they do not prove uniform physical admission.")


if __name__ == "__main__":
    main()
