"""Enclose the flat October mean gap before diagonalization on the entire Bloch zone."""

from fractions import Fraction as F
import json
from math import ceil
from certify_bloch_gap import bessel_bounds, evaluate, shell_polynomials


def q_bounds(z):
    lower1, upper1 = bessel_bounds(1, z)
    lower3, upper3 = bessel_bounds(3, z)
    return lower3 / upper1, upper3 / lower1


def first_gap(a):
    assert a > 0
    return 3 * a / (1 + a)


def certify():
    mass = -F(1, 2592)
    floor = 3 * mass / (1 + mass)
    rows = shell_polynomials()

    def cell_moments(q):
        averages = [(F(n, 81), evaluate(r, q), evaluate(c, q)) for n, r, c in rows]
        return (
            sum(w * x for w, x, _ in averages),
            sum(w * c for w, _, c in averages),
            sum(w * x * x for w, x, _ in averages),
        )

    # 1-cos(p_i/3) >= p_i^2/19 using |p_i| <= pi/3 and pi < 22/7.
    assert F(1, 18) - F(22, 21) ** 2 / 1944 > F(1, 19)
    outer = F(1, 3)
    inner = F(9, 100)
    zlo = F(333, 100)
    # Tighter rational rounding than 1/1000 at the charged witness.
    qhi = ceil(q_bounds(zlo)[1] * 10**6) * F(1, 10**6)
    upper = floor + cell_moments(qhi)[0]
    assert upper < F(1, 72)
    # A two-component charged trial retains the off-diagonal Schur gain at p=0.
    trial_end = F(1669, 500)
    left = F(277179, 10**6)
    right = F(55599, 200000)
    assert q_bounds(zlo)[0] > left and q_bounds(trial_end)[1] < right
    assert max(evaluate(row, right) for _, row, _ in rows) < F(1, 10)
    A = cell_moments(right)[0]
    variance_lower = cell_moments(left)[2] - A * A
    assert variance_lower > 0
    trial_form = floor + A - F(1, 72) - variance_lower / (F(31, 10) - F(1, 72))
    assert trial_form < -F(1, 10**6)
    all_r = []

    def high(radius):
        angle = (2 * F(314, 100) / 3 - radius) / 3
        return first_gap(mass + angle**2 / 2 - angle**4 / 24)

    for z, qstart, target in (
        (F(339, 100), 283, F(1, 72)),
        (F(364, 100), 308, F(1, 64)),
        (F(364, 100), 308, F(33, 2048)),
    ):
        assert q_bounds(z)[0] > F(qstart, 1000)
        outer_gap = first_gap(mass + outer**2 / 19)
        assert outer_gap > target
        smallest = []
        for lower_radius, upper_radius in ((F(0), inner), (inner, outer)):
            central = first_gap(mass + lower_radius**2 / 19) if lower_radius else floor
            h = high(upper_radius) - target
            assert h > 0
            margins = []
            for j in range(qstart, 450):
                qlo = F(j, 1000)
                qhi_cell = F(j + 1, 1000)
                A = cell_moments(qlo)[0]
                _, C, N = cell_moments(qhi_cell)
                expectation = A - upper_radius**2 * C / 2
                assert expectation > 0
                margins.append(
                    central + expectation - target - (N - expectation**2) / h
                )
            assert min(margins) > 0, (z, lower_radius, float(min(margins)))
            smallest.append(str(min(margins)))
        # Reuse the rank-one Schur estimate at |p_i|<1/3 and q>=9/20.
        q = F(9, 20)
        cosine = F(17, 18)
        w = ((1 + 2 * cosine * q) / 3) ** 8
        total = ((1 + 2 * q * q) / 3) ** 4
        w1 = ((1 + 2 * cosine) / 3) ** 8
        assert 1 / w1 < total / w
        h = high(outer) - target
        tail = floor - target + w * h / (h + total - w)
        assert tail > 0
        all_r.append(
            dict(
                z_at_least=str(z),
                target=str(target),
                outer_margin=str(outer_gap - target),
                radial_schur_margins=smallest,
                rank_one_margin=str(tail),
            )
        )
    return dict(
        mass_cap=["-1/2592", "0"],
        lower_bounds=all_r,
        charged_trial_mass=str(mass),
        charged_trial_z_at_most=str(zlo),
        charged_trial_q_at_most=str(qhi),
        charged_trial_upper=str(upper),
        two_component_trial_z_at_most=str(trial_end),
        two_component_unscaled_form_upper=str(trial_form),
    )


if __name__ == "__main__":
    print(json.dumps(certify(), indent=2))
