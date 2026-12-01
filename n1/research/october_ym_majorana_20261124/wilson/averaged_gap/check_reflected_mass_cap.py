"""Uniform determinant bound from relative short-square intervals across the mass cap."""

from fractions import Fraction

from flint import arb, arb_series, ctx

from check_reflected_compact_endpoints import fourier_squares, nodes_for
from ward_reflected_moment_bounds import reflected_rules


def determinant_floor(period):
    nodes = nodes_for(period)
    physical = period // 3
    cap = arb(1) / 2592
    order = 4
    center = fourier_squares(period, arb_series([0, 1], prec=order + 1), len(nodes))
    full_cap = (-cap).union(cap)
    whole = fourier_squares(period, arb_series([full_cap, 1], prec=order + 1), len(nodes))
    tolerance = Fraction(1, 2**32)
    coefficients = {}
    for time in (physical - 1, physical, physical + 1):
        for side, rule in reflected_rules(period, time, nodes):
            # Each face of the independent relative input box is a fixed linear
            # functional of the reference squares for every mass in the cap.
            for spin in range(2):
                for probe in range(3):
                    series = [arb(0) for _ in range(order + 1)]
                    for opposite, lag, c in rule:
                        sp = 1 - spin if opposite else spin
                        weight = c + (1 if side else -1) * abs(c) * tolerance
                        weight = arb(weight.numerator) / weight.denominator
                        for i in range(order):
                            series[i] += weight * center[sp][lag][probe][i]
                        series[order] += weight * whole[sp][lag][probe][order]
                    coefficients[spin, time, probe, side] = series

    floors = []
    for panel in range(8):
        mass = (cap * (panel - 4) / 4).union(cap * (panel - 3) / 4)
        estimates = {}
        for key, series in coefficients.items():
            value = series[-1]
            for term in reversed(series[:-1]):
                value = term + mass * value
            estimates[key] = value
        squares = {}
        for spin in range(2):
            for time in (physical - 1, physical, physical + 1):
                for probe in range(3):
                    key = (spin, time, probe)
                    lower = estimates[(*key, 0)].lower()
                    upper = estimates[(*key, 1)].upper()
                    assert lower <= upper
                    squares[key] = lower.union(upper)
        derivatives = []
        for spin in range(2):
            # Centered derivative of the full + electric - magnetic square.
            change = sum(sign * (squares[spin, physical + 1, probe] -
                                 squares[spin, physical - 1, probe])
                         for probe, sign in ((0, 1), (1, -1), (2, 1)))
            derivatives.append(change / 2)
        determinant = -(squares[0, physical, 2] * derivatives[1] +
                        squares[1, physical, 2] * derivatives[0])
        assert determinant > arb(14) / 10**14
        floors.append(int((determinant.lower() * 10**15).floor().unique_fmpz()))
    return min(floors)


def main():
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    ctx.prec = 200
    ctx.cap = 5
    for period in range(51, 73, 3):
        print(f"N={period} full_cap_determinant_floor_in_1e-15={determinant_floor(period)}",
              flush=True)


if __name__ == "__main__":
    main()
