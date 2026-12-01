"""Exact physical-cut Ward intervals from reflected short-lag Gram enclosures."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from check_physical_cut_short_moments import add, multiply, physical_fit, subtract


def rational(value):
    if type(value) not in (int, str, Fraction):
        raise ValueError("Use integers or quoted rational numbers")
    return Fraction(value)


def hermite_coefficients(exponents, power, nodes):
    """Match the value and first derivative of x**power at positive rational nodes."""
    matrix = []
    for x in nodes:
        # Multiply the derivative equation by x to avoid negative exponents.
        powers = [x**j for j in exponents]
        matrix.append(powers + [x**power])
        matrix.append([j * a for j, a in zip(exponents, powers)] + [power * x**power])
    size = len(matrix)
    for col in range(size):
        pivot = next(row for row in range(col, size) if matrix[row][col])
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        divisor = matrix[col][col]
        matrix[col] = [v / divisor for v in matrix[col]]
        for row in range(size):
            if row != col and matrix[row][col]:
                factor = matrix[row][col]
                matrix[row] = [v - factor * w for v, w in zip(matrix[row], matrix[col])]
    return [row[-1] for row in matrix]


def reflected_rules(period, time, nodes):
    """Return each lower/upper rule as (opposite spin, short lag index, coefficient)."""
    degree = len(nodes)
    horizon = period - 6
    for high_count in (degree - 1, degree):
        low_count = 2 * degree - high_count
        powers = [*range(low_count), *range(horizon - high_count + 1, horizon + 1)]
        coefficients = hermite_coefficients(powers, time - 3, nodes)
        rule = [(power >= low_count, horizon - power if power >= low_count else power, c)
                for power, c in zip(powers, coefficients)]
        yield high_count % 2, rule


def enclose(period, nodes, moments):
    """moments[+,-][lag-3][EE,BB,full] contains rational [lower,upper] pairs."""
    if type(period) is not int or period < 36 or period % 3:
        raise ValueError("Require a three-divisible period at least 36")
    nodes = tuple(map(rational, nodes))
    degree = len(nodes)
    if not nodes or min(nodes) <= 0 or len(set(nodes)) != degree:
        raise ValueError("Require distinct positive nodes")
    if degree >= period // 3 - 4:
        raise ValueError("Short-gap data must end before the first target")
    if len(moments) != 2 or any(len(spin) != degree + 1 for spin in moments):
        raise ValueError("Supply both spins at gaps 3 through 3 + len(nodes)")
    rows = []
    for spin in moments:
        parsed = []
        for row in spin:
            if len(row) != 3 or any(len(pair) != 2 for pair in row):
                raise ValueError("Each lag needs intervals for electric, magnetic, and full squares")
            intervals = [tuple(map(rational, pair)) for pair in row]
            if any(lo > hi or hi < 0 for lo, hi in intervals):
                raise ValueError("Invalid interval for a nonnegative square")
            parsed.append([(max(lo, 0), hi) for lo, hi in intervals])
        rows.append(parsed)
    target = period // 3
    horizon = period - 6
    by_spin = [[], []]
    for time in (target - 1, target, target + 1):
        bounds = {}
        for side, rule in reflected_rules(period, time, nodes):
            for spin in range(2):
                for probe in range(3):
                    value = (0, 0)
                    for opposite, index, c in rule:
                        pair = rows[1 - spin if opposite else spin][index][probe]
                        value = add(value, multiply((c, c), pair))
                    bounds[spin, probe, side] = value[side]
        for spin in range(2):
            squares = []
            for probe in range(3):
                # x**k <= (1-k/H) + (k/H)*x**H on the whole positive axis.
                weight = Fraction(time - 3, horizon)
                chord = ((1 - weight) * rows[spin][0][probe][1]
                         + weight * rows[1 - spin][0][probe][1])
                squares.append((max(0, bounds[spin, probe, 0]),
                                min(chord, bounds[spin, probe, 1])))
            if any(lo > hi for lo, hi in squares):
                raise ValueError("Moment intervals violate a thermal positivity bound")
            electric, magnetic, full = squares
            by_spin[spin].append((full, subtract(electric, magnetic)))
    return physical_fit(*by_spin)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with period, nodes, and moments")
    data = json.loads(parser.parse_args().input.read_text())
    result = enclose(data["period"], data["nodes"], data["moments"])
    print(json.dumps({key: [str(x) for x in pair]
                      for key, pair in zip(("P_over_Z_squared", "delta_over_Z_squared"), result)}))


if __name__ == "__main__":
    main()
