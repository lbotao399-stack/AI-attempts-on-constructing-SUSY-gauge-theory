"""Exact four-reading sign and perturbation bounds for the compact m=-1/2 comparator."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import comb
from pathlib import Path
from runpy import run_path

DIAGONAL_SHA256 = "86ca8ea9a86500de05e8c6abd9ffe8b5bc3c6f519d5e4a15a2635e19f57c9588"


def early_enclosures(rows):
    # Preserve the donor's two early source entries in each spin before ratio reduction.
    return [(value.lower(), value.upper()) for early, _late in rows for value in early]


def root_upper(value, degree):
    """Upper grid enclosure by exact comparison after taking the integer power."""
    if value == 0:
        return Fraction(0)
    scale = 10**9
    target = value.numerator * scale**degree

    def exceeds_target(tick):
        return tick**degree * value.denominator >= target

    low, high = 0, scale
    while not exceeds_target(high):
        high *= 2
    while low + 1 < high:
        midpoint = (low + high) // 2
        if exceeds_target(midpoint):
            high = midpoint
        else:
            low = midpoint
    return Fraction(high, scale)


def sign_margin(readings, minimum, maximum, error):
    readings = [(low * (1 - error), high * (1 + error)) for low, high in readings]
    minimum_gap = minimum // 3 + 2
    maximum_gap = (maximum + 2) // 3 + 2
    bounds = []
    # readings are +electric, +magnetic, -electric, -magnetic, in this order.
    for dominant, minor, opposite_dominant, opposite_minor in (
        (0, 1, 3, 2),
        (3, 2, 0, 1),
    ):
        norm = readings[dominant][0]
        assert norm > 0
        u = readings[minor][1] / norm
        ratio = readings[opposite_dominant][1] / norm
        opposite = readings[opposite_minor][1] / norm
        assert 0 < opposite < 1 and 0 < u < ratio
        # s increases with the gap and v decreases with it on these intervals.
        s = root_upper(opposite**2, maximum_gap)
        v = root_upper(u ** (minimum_gap - 2) * ratio**2, minimum_gap)
        x = (1 - s * s) / 2 - u - v
        y = 1 - s - u
        assert x > 0 and y > 0
        bounds.append((x, y))
    (xp, yp), (xm, ym) = bounds
    return (xp * ym + xm * yp) / 4


def certify_cell(readings, low, high):
    margins = [sign_margin(readings, low, high, e) for e in (0, Fraction(1, 3))]
    return dict(periods=[low, high], lower_billionths=[int(10**9 * m) for m in margins])


def shell_sum(degree, cutoff):
    """Sum q^degree (3/8)^q from cutoff+1 to infinity, exactly."""
    ratio = Fraction(3, 8)
    complete = [1 / (1 - ratio)]
    for j in range(1, degree + 1):
        complete.append(
            ratio / (1 - ratio) * sum(comb(j, k) * complete[k] for k in range(j))
        )
    return complete[degree] - sum(q**degree * ratio**q for q in range(cutoff + 1))


def certify_large_periods(outer, inner):
    # Momentum label maximum 12, or 28; use pi^2<10 and |k_i|<=2*pi*q/N.
    for cutoff, denominator in ((12, Fraction(7, 5)), (28, Fraction(7, 6))):
        # exp(E_f)-A >= 2-(1/2+w); w<=6*pi^2*cutoff^2/N^2.
        assert Fraction(3, 2) - Fraction(60 * cutoff**2, 384**2) >= denominator
    inner_price = Fraction(120 * 12**2) / Fraction(7, 5) ** 2
    outer_price = Fraction(120 * 28**2) / Fraction(7, 6) ** 2
    assert inner_price < 9000 and outer_price == 69120
    # For N >=384 the opposite fermion arc costs N^2 2^{-(N/3+2)} < 1.
    assert 384**2 < 2 ** (384 // 3 + 2)
    # The bound decreases at successive admissible periods.
    assert (384 + 3) ** 2 < 2 * 384**2
    # In the omitted shells with 320*q^2 < N^2, w < 60/320.
    # Otherwise N^2 itself is at most 320*q^2.
    assert Fraction(120) / (Fraction(3, 2) - Fraction(60, 320)) ** 2 < 320
    omitted = 28 * 60320 * (shell_sum(3, 28) + 320 * shell_sum(5, 28))
    assert omitted < 9000
    entries = []
    for dominant, opposite in ((0, 3), (3, 0)):
        lower = outer[dominant][0]
        upper = outer[opposite][1]
        assert lower > 96 and upper / lower < Fraction(8, 7)
        # All diagonal mode sums are positive, so remove the inner part by its lower bound.
        shell_upper = upper - inner[opposite][0]
        assert shell_upper >= 0
        price = (
            (inner_price + 1) * upper + (outer_price + 1) * shell_upper + omitted
        ) / lower
        assert price < 17000
        entries.append((price.numerator + price.denominator - 1) // price.denominator)
    # For N>=6000, x*N, y*N increase in these explicit bounds.
    n = 6000
    assert Fraction(16 * 34000, 7 * n * n) < Fraction(1, 256)
    # log(2)>2/3, and N^(12/(N+6))<=2 for N>=6000.
    # The latter follows from 2^(N/12)>=N at N=96 and its increase by blocks of 12.
    assert 2**8 >= 107 and 2 * 96 >= 96 + 12
    assert Fraction(32 * n, n + 70) - Fraction(3 * 34000, n) > 14
    assert Fraction(32 * n, n + 38) - Fraction(34000, n) > 26
    return dict(
        start=6000,
        compact_scaled_minority_ratio_ceil=entries,
        compact_reverse_dominant_ratio_upper="8/7",
        relative_perturbation="1/3",
        perturbed_scaled_numerator_floor=182,
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--source-dir",
        type=Path,
        required=True,
        help="Directory with the two pinned PR #292 interval source files",
    )
    parser.add_argument(
        "--diagonal-source",
        type=Path,
        default=Path(__file__).with_name("check_ward_two_clock_diagonal_endpoint.py"),
        help="Pinned full compact diagonal summation verifier",
    )
    args = parser.parse_args()
    if sha256(args.diagonal_source.read_bytes()).hexdigest() != DIAGONAL_SHA256:
        raise ValueError("Unexpected compact diagonal summation source")
    donor = run_path(str(args.diagonal_source))
    source = donor["load_inputs"](args.source_dir)
    # This private run_path namespace retains every summand and its original interval.
    # Its previous final callback discarded the cross-spin norm ratio needed here.
    donor["prefix"].__globals__["certify"] = early_enclosures
    donor["tail"].__globals__["certify"] = early_enclosures
    results = []
    for period in range(36, 96, 3):
        results.append(certify_cell(donor["prefix"](period, source), period, period))
    for minimum, maximum in ((96, 128), (128, 192), (192, 384)):
        results.append(
            certify_cell(donor["tail"](minimum, maximum, 28, source), minimum, maximum)
        )
    outer = donor["tail"](384, None, 28, source)
    inner = donor["tail"](384, None, 12, source)
    results.append(certify_cell(outer, 384, 6000))
    record = dict(
        mass="-1/2",
        clock_shift=-1,
        lower_billionths_order=["compact", "relative error 1/3"],
        normalized_quantity="-P/(A_plus A_minus)",
        finite_ranges=results,
        all_larger_periods=certify_large_periods(outer, inner),
    )
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
