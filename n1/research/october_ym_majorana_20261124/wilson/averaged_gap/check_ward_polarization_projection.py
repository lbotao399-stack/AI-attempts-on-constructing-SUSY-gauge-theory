"""Certify the fitted Ward mass at 24 compact-reference endpoints with input tolerance."""

from functools import lru_cache

from flint import arb, arb_mat, ctx

from check_reflected_compact_endpoints import fourier_squares
from ward_polarization_projection import projection_data, residual_bound, ward_contrast


def endpoint(period, sign):
    cut = period // 3
    last = cut if (period, sign) == (39, -1) else cut - 1
    base = {(39, -1): 11, (45, -1): 13}.get((period, sign), last)
    depth = 4 if (period, sign) == (42, -1) else 2
    tolerance_bits = 24 if period <= 42 else (22 if period == 45 else 20)
    full_powers = range(-depth, last - base + 1)
    electric_powers = range(-depth, min(last - cut - 1, (last - base) // 2) + 1)
    rows = fourier_squares(period, arb(sign) / 2592, period // 2 - 3)
    uncertainty = arb(1, arb(2) ** -tolerance_bits)

    def spin_input(spin, multiplier):
        @lru_cache(None)
        def sample(gap, probe):
            assert 3 <= gap <= period - 3
            assert probe == 2 or gap <= last
            if 2 * gap <= period:
                value = rows[spin][gap - 3][probe]
            else:
                value = rows[1 - spin][period - gap - 3][probe]
            assert value > 0
            return value * multiplier

        def full(gap):
            return sample(gap, 2)

        def electric(gap):
            return sample(gap, 0)

        def mixed(gap):
            return (electric(gap) + full(gap) - sample(gap, 1)) / 2

        data = projection_data(base, cut, full_powers, full, mixed, electric(base),
                               electric_powers=electric_powers, electric=electric)
        return data, full

    full_at_cut, slopes, mixed_slopes = [], [], []
    for spin in (0, 1):
        reference, _ = spin_input(spin, 1)
        solution = arb_mat(reference[0]).solve(arb_mat(list(zip(reference[1], reference[2]))))
        trials = [[solution[i, j].mid() for i in range(solution.nrows())] for j in (0, 1)]
        data, full = spin_input(spin, uncertainty)
        center, electric_error, slope_error = residual_bound(data, *trials)
        assert electric_error.upper() >= 0 and slope_error.upper() >= 0
        radius = (electric_error.upper() * slope_error.upper()).sqrt()
        mixed_slopes.append(center + arb(0, radius))
        full_at_cut.append(full(cut))
        slopes.append((full(cut - 1) - full(cut + 1)) / 2)
        # The withheld mixed derivative is used only for this independent readback.
        def reference_mixed(gap):
            ee, bb, pp = rows[spin][gap - 3]
            return (ee + pp - bb) / 2
        direct = (reference_mixed(cut - 1) - reference_mixed(cut + 1)) / 2
        assert mixed_slopes[-1].contains(direct)

    determinant = 2 * (full_at_cut[0] * mixed_slopes[1] + full_at_cut[1] * mixed_slopes[0])
    contrast = sign * ward_contrast(arb(sign) / 10**5, full_at_cut, slopes, mixed_slopes)
    assert determinant > arb(1) / 10**13 and contrast > 0
    return tolerance_bits, last, (contrast.lower() * 10**19).floor().unique_fmpz()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    ctx.prec = 384
    for n in range(39, 73, 3):
        for orientation in (-1, 1):
            bits, lag, lower = endpoint(n, orientation)
            print(f"N={n} sign={orientation} bits={bits} last_plane_gap={lag} "
                  f"signed_contrast_lower_in_1e-19={lower}", flush=True)
