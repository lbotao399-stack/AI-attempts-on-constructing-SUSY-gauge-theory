from collections import Counter
from itertools import combinations_with_replacement
from math import comb, factorial

from mpmath import iv

iv.dps = 45
S = iv.mpf(1) / 3


def jet(q, sign, power, winding_sign):
    left = iv.exp(-q * S)
    right = iv.exp(-q * (1 - S))
    winding = iv.exp(-q)
    boundary = 1 + winding_sign * winding
    denominator = 2 * q**power * boundary
    values = []
    q_derivatives = []
    for index in range(4):
        first = left * (-q)**index
        second = sign * right * q**index
        value = (first + second) / denominator
        denominator_derivative = power / q - winding_sign * winding / boundary
        slope = (index / q - denominator_derivative) * value
        slope -= (S * first + (1 - S) * second) / denominator
        values.append(value)
        q_derivatives.append(slope)
    return values, q_derivatives


def add(*vectors):
    return [sum(terms) for terms in zip(*vectors)]


def scale(a, vector):
    return [a * value for value in vector]


def multiply(lhs, rhs):
    return [
        sum(comb(n, j) * lhs[j] * rhs[n - j] for j in range(n + 1))
        for n in range(4)
    ]


def build_grouped_coefficients(radius):
    mode_counts = Counter()
    for modes in combinations_with_replacement(range(radius + 1), 3):
        if not any(modes):
            continue
        multiplicity = 6
        for count in Counter(modes).values():
            multiplicity //= factorial(count)
        multiplicity *= 2**sum(number > 0 for number in modes)
        key = tuple(sum(number**power for number in modes) for power in (2, 4, 6))
        mode_counts[key] += multiplicity
    assert sum(mode_counts.values()) == (2 * radius + 1)**3 - 1

    zero = iv.mpf(0)
    # Store constants and mu coefficients for all four channels and orders.
    # Each slot is the four-entry s-derivative vector.
    sums = [[[zero] * 4 for _ in range(2)] for _ in range(8)]

    two_pi = 2 * iv.pi
    p2, p4, p6 = (two_pi**degree for degree in (2, 4, 6))
    for (x2, x4, x6), count in mode_counts.items():
        q2, q4, q6 = p2 * x2, p4 * x4, p6 * x6
        q = iv.sqrt(q2)
        omega = (q2**2 + q4) / 8
        eta = -q6 / 48 - q2 * q4 / 12 - q2**3 / 16
        gamma = -(q2**2 + q4) / (24 * q)
        electric = q2**2 / 4 + q4 / 12
        magnetic = -q2**2 / 4 - 5 * q4 / 12

        g, g_q = jet(q, 1, 1, -1)
        f, f_q = jet(q, -1, 1, 1)
        v, v_q = jet(q, 1, 0, 1)
        negative_d, negative_d_q = jet(q, -1, 0, -1)
        d, d_q = scale(-1, negative_d), scale(-1, negative_d_q)
        g2 = add(scale(gamma, g_q), scale(-q2 / 6, g))
        f2 = add(scale(4 * gamma, f_q), scale(-2 * q2 / 3, f))
        v2 = add(scale(4 * gamma, v_q), scale(-q2 / 2, v))
        d2 = scale(gamma, d_q)

        fg = multiply(f, g)
        fg2 = add(multiply(f2, g), multiply(f, g2))
        vg = multiply(v, g)
        vg2 = add(multiply(v2, g), multiply(v, g2))
        df = multiply(d, f)
        df2 = add(multiply(d2, f), multiply(d, f2))
        c1_2_base = scale(magnetic - electric, fg)
        e1_0_base = scale(-2 * q2, fg)
        e1_2_base = add(scale(-electric, fg), scale(-2 * q2, fg2))
        e2_0 = scale(2 * q2, add(vg, scale(-1, df)))
        e2_2 = add(
            scale(electric, vg), scale(2 * q2, vg2),
            scale(-magnetic, df), scale(-2 * q2, df2),
        )
        c2_2 = add(
            scale(electric + magnetic, vg), scale(4 * q2, vg2),
            scale(-2 * magnetic, df), scale(-4 * q2, df2),
        )
        modes = [
            ([zero] * 4, [zero] * 4),
            (scale(omega, c1_2_base), c1_2_base),
            (scale(2, e2_0), [zero] * 4),
            (c2_2, [zero] * 4),
            (scale(omega, e1_0_base), e1_0_base),
            (add(scale(omega, e1_2_base), scale(-2 * q2 * eta, fg)), e1_2_base),
            (e2_0, [zero] * 4),
            (e2_2, [zero] * 4),
        ]
        for pair, contributions in zip(sums, modes):
            for index, vector in enumerate(contributions):
                pair[index] = add(pair[index], scale(12 * count, vector))

    c1_zero = [-3 * (1 - 2 * S), iv.mpf(6), zero, zero]
    e1_zero = scale(2, c1_zero)
    c2_zero = [iv.mpf(18), zero, zero, zero]
    e2_zero = [iv.mpf(12), zero, zero, zero]
    sums[0][1] = add(sums[0][1], c1_zero)
    sums[4][1] = add(sums[4][1], e1_zero)
    sums[2][0] = add(sums[2][0], c2_zero)
    sums[6][0] = add(sums[6][0], e2_zero)
    return sums


def omitted_jet_tail(radius):
    # For each full jet at |mu| <= 1000 use 10^6 q^16 exp(-2q/3).
    # Shell n has <=26 n^2 points, 6n < q < 12n, and exp(4)>50.
    start = radius + 1
    ratio = (iv.mpf(start + 1) / start)**18 / 50
    first = iv.mpf(26 * 10**6 * 12**16 * start**18) / 50**start
    bound = first / (1 - ratio)
    return iv.mpf([-bound.b, bound.b])


def ratio(sums, mu, tail):
    expanded = [
        [constant + mu * slope + tail for constant, slope in zip(*pair)]
        for pair in sums
    ]
    c1, c2, e1, e2 = [
        (constant, second) for constant, second in zip(expanded[::2], expanded[1::2])
    ]
    (d_c1, d_c2, d_e1, d_e2) = [
        (constant[1], second[1] + constant[3] / 6)
        for constant, second in (c1, c2, e1, e2)
    ]
    den_0 = -c2[0][0] * d_e2[0]
    den_2 = -c2[1][0] * d_e2[0] - c2[0][0] * d_e2[1]
    num_0 = d_c1[0] * d_e2[0] - d_c2[0] * d_e1[0]
    num_2 = (
        d_c1[1] * d_e2[0] + d_c1[0] * d_e2[1]
        - d_c2[1] * d_e1[0] - d_c2[0] * d_e1[1]
    )
    return num_0 / den_0, num_2 / den_0 - num_0 * den_2 / den_0**2, den_0


if __name__ == "__main__":
    radius = 36
    sums = build_grouped_coefficients(radius)
    tail = omitted_jet_tail(radius)
    beta, _, determinant = ratio(sums, iv.mpf(0), tail)
    assert beta.a > iv.mpf("768.94802") and beta.b < iv.mpf("768.94804")
    _, second, _ = ratio(sums, -beta, tail)
    root_second = -second
    assert root_second.b < 0
    assert determinant.a > iv.mpf("7686.11344") and determinant.b < iv.mpf("7686.11346")
    print("Certified omitted jet tail", tail)
    print("Certified beta", beta)
    print("Certified N^-6 ordered root coefficient", root_second)
    print("Certified scaled leading determinant", determinant)
