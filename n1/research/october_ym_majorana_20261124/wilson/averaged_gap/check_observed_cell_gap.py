"""Exact SU(2) cycle and Neumann-cell bounds at prescribed temporal products."""

from fractions import Fraction as F

from certify_bloch_gap import bessel_bounds
from check_full_cap_noise_gap import scalar_certificate, upward_noise


def cycle_tail(x):
    return x * (4 - 3*x + x*x) / (1 - x)**3


def check_period(ratio, side, transverse_limit=None):
    columns = side if transverse_limit is None else min(side, transverse_limit)
    loss = 2 * columns**3 * cycle_tail(ratio**side)
    # D(r^(n+1)) <= r D(r^n) by the positive series for D.
    growth = (F(side + 1, side)**3 if columns == side else 1)
    assert growth * ratio < 1 and loss <= F(7, 1000)
    return -(-loss.numerator * 10**6 // loss.denominator)


if __name__ == "__main__":
    margin = scalar_certificate(upward_noise(F(91, 25)), F(1, 3200),
                                gram_retention=F(993, 1000))
    assert margin > F(186, 10**9)
    print("retained Gram 993/1000; fine margin > 186/10^9")
    rows = ((F(91, 25), F(63, 100), 33, 40),
            (F(4), F(659, 1000), 37, 45),
            (F(8), F(41, 50), 77, 106),
            (F(16), F(227, 250), 158, 244))
    for stiffness, ratio, local_side, global_side in rows:
        assert bessel_bounds(2, stiffness)[1] < ratio * bessel_bounds(1, stiffness)[0]
        local_loss = check_period(ratio, local_side, 15)
        global_loss = check_period(ratio, global_side)
        print(stiffness, ratio, local_side, global_side,
              "loss in millionths <=", local_loss, global_loss)
    assert cycle_tail(F(1, 16)) < F(5, 16)
    assert F(10, 2048) < F(7, 1000)
    universal = -F(3, 2591)
    assert F(7, 8) * F(33, 2048) + F(1, 8) * universal > F(1, 72)
    assert F(9, 10) * F(193, 12288) + F(1, 10) * universal > F(1, 72)
