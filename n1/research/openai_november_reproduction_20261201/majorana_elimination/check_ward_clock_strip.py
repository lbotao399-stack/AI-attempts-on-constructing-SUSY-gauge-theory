"""Independent interval replay for the compact Ward reference and half-strip interpolation.

Uses python-flint with 200-bit Arb. At each fixed N the source convention is
the g-down-to-zero limit of each signed-vacuum-normalized readout divided by
g^2. Thus W, delta and P printed below are in g^4 units. For the original
undivided Ward determinants, delta and P are divided by Z_m^2 g^4.

Source: commit 375d6163f41b28920b69e719b300b5aaa38eb3a5, file
n1/research/cliff40_20261126/15/b08_physical/determinant/all_period_reference_determinant.md,
equations (4), (11), (12), (14). All spatial momenta, the compact harmonic
curvature and both temporal images enter the six undifferentiated rows.
"""
from itertools import combinations_with_replacement

from flint import arb, ctx


def reference_rows(period):
    b_zero = arb(2591) / 2592
    axis = []
    for i in range(period // 2 + 1):
        defect = 1 - (arb(2 * i) / period).cos_pi()
        multiplicity = 1 if i == 0 or 2 * i == period else 2
        axis.append((defect, 1 - defect / 2, defect * (2 - defect), multiplicity))

    rows = [[arb(0) for _ in range(7)] for _ in range(period // 2 + 2)]
    total_multiplicity = 0
    for i, j, k in combinations_with_replacement(range(len(axis)), 3):
        di, hi, si, oi = axis[i]
        dj, hj, sj, oj = axis[j]
        dk, hk, sk, ok = axis[k]
        permutations = 1 if i == k else (3 if i == j or j == k else 6)
        multiplicity = oi * oj * ok * permutations
        total_multiplicity += multiplicity
        if k:
            w = di + dj + dk
            b = b_zero + w
            cosh_b = 1 + w
            sinh_b = (w * (2 + w)).sqrt()
            cosh_f = (b * b + 1 + si + sj + sk) / (2 * b)
            sinh_f = ((cosh_f - 1) * (cosh_f + 1)).sqrt()
            exp_b = cosh_b + sinh_b
            exp_f = cosh_f + sinh_f
            factor = (3 * multiplicity /
                      (period**3 * b * sinh_b * (1 - exp_b**(-period))
                       * (1 + exp_f**(-period))))
            electric = (w + 2) * (hi * (dj + dk) + hj * (di + dk) + hk * (di + dj))
            magnetic = si * (hj + hk) + sj * (hi + hk) + sk * (hi + hj)
            a = (b - cosh_f) / sinh_f
            r = sinh_b / sinh_f
        else:
            exp_b = arb(1)
            exp_f = 1 / b_zero
            # The two equal boson images supply the other factor 2 in (12).
            factor = 3 / (period**4 * b_zero * (1 + exp_f**(-period)))
            electric, magnetic, r, a = 2, 1, 0, -1

        near_b = near_f = arb(1)
        far_b = exp_b**(-period)
        far_f = exp_f**(-period)
        for row in rows:
            x = factor * (near_b + far_b) * (near_f + far_f)
            z = factor * (near_b + far_b) * (near_f - far_f)
            y = factor * (near_b - far_b) * (near_f - far_f)
            difference = electric - magnetic
            total = electric + magnetic
            cross = magnetic * r * y
            row[0] -= difference * a * z
            row[1] += total * x + 2 * cross
            row[2] += electric * x + cross
            row[3] -= electric * a * z
            row[4] -= difference * x
            row[5] += total * a * z
            row[6] += electric * x  # sum of both pure electric spin norms
            near_b /= exp_b
            far_b *= exp_b
            near_f /= exp_f
            far_f *= exp_f
    assert total_multiplicity == period**3
    return rows


def readings(rows, clock):
    c1, c2 = rows[clock][:2]
    dc1, dc2, tau1, tau2, s1, s2 = [
        (after - before) / 2
        for after, before in zip(rows[clock + 1][:6], rows[clock - 1][:6], strict=True)
    ]
    return c1 * dc1 - c2 * dc2, c1 * tau2 - c2 * tau1, s2 * tau1 - s1 * tau2


def half_strip(rows, period, target, p):
    length = period - 2 * p
    last_node = length // 2
    target_node = target - p

    def coordinate(n, m):
        return ((arb(n - m) / (2 * length)).sin_pi() /
                (arb(n + m) / (2 * length)).sin_pi())

    def product(n):
        result = arb(1)
        for m in range(1, last_node + 1):
            if n != m:
                result *= abs(coordinate(n, m))
        return result

    target_product = product(target_node)
    estimates = [arb(0) for _ in range(3)]
    noise = arb(0)
    for n in range(1, last_node + 1):
        if n == target_node:
            continue
        sign = (-1)**(abs(n - target_node) + 1)
        coefficient = sign * (1 - coordinate(n, target_node)**2) * target_product / product(n)
        noise += abs(coefficient)
        for i, value in enumerate(readings(rows, n + p)):
            estimates[i] += coefficient * value
    return target_product, noise, estimates


def check_between(value, lower, upper):
    assert arb(lower) < value < arb(upper), (value, lower, upper)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable all interval checks.")
    ctx.prec = 200
    terms = 1000
    sine = [(arb(k) / 3).sin_pi() for k in range(6)]
    partial = sum(sine[k % 6] / k**2 for k in range(1, terms + 1))
    assert 15 * (partial - arb(1) / terms) / (2 * arb.pi()) > arb(11).log()
    period, target, p = 60, 20, 4
    rows = reference_rows(period)
    source_norm = rows[p-1][1] + rows[p-1][6]
    exact = readings(rows, target)
    target_product, noise, estimates = half_strip(rows, period, target, p)
    check_between(target_product, "6.7234316475594e-17", "6.7234316475596e-17")
    check_between(noise, "5.7999448819808", "5.7999448819810")
    certified_error = 16 * source_norm**2 * target_product
    print("early norm", source_norm.str(15), "rigorous error", certified_error.str(15))
    assert source_norm < arb(8451) / 10**6 and certified_error < arb(77) / 10**21
    assert estimates[2] + certified_error < 0
    intervals = [
        ("1.56937322857754e-12", "1.56937322857756e-12", "1.661e-25"),
        ("7.86539269157198e-13", "7.86539269157200e-13", "3.817e-26"),
        ("-2.56095672790515e-16", "-2.56095672790513e-16", "1.588e-25"),
    ]
    print("N=60, t=20, p=4, m=-1/2592, 25 sampled clocks")
    print("Blaschke product", target_product.str(15))
    print("absolute coefficient sum", noise.str(15))
    for name, value, estimate, (lower, upper, error_limit) in zip(
            ("W", "delta", "P"), exact, estimates, intervals):
        check_between(value, lower, upper)
        residual = abs(estimate - value)
        check_between(residual, "0", error_limit)
        print(name, value.str(15), "interpolant", estimate.str(15), "residual", residual.str(15))
    check_between(estimates[2], "-2.56095672949220e-16", "-2.56095672949218e-16")


if __name__ == "__main__":
    main()
