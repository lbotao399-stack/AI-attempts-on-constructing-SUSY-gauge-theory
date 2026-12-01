"""Certify Ward signs from perturbed short-gap Fourier inputs. Requires python-flint 0.9.0."""

from fractions import Fraction
from itertools import combinations_with_replacement

from flint import arb, ctx

from ward_reflected_moment_bounds import enclose


def nodes_for(period):
    below_one = ["1/12", "1/6", "1/3", "1/2", "2/3"]
    if period >= 66:
        below_one.insert(2, "1/4")
    if period >= 54:
        below_one.append("4/5")
    if period == 51 or period >= 60:
        below_one.append("19/20")
    left = list(map(Fraction, below_one))
    return left + ([Fraction(1)] if period >= 54 else []) + [1 / q for q in reversed(left)]


def dyadic_interval(ball):
    scale = 2**180
    lower = (ball * scale).lower().floor().unique_fmpz()
    upper = (ball * scale).upper().ceil().unique_fmpz()
    return Fraction(int(lower), scale), Fraction(int(upper), scale)


def fourier_squares(period, mass, degree):
    """Return reference limits of (EE, BB, full)/g^2, including compact curvature."""
    gaps = range(3, 4 + degree)
    rows = [[[] for _ in gaps] for _ in range(2)]
    b = 1 + mass
    factor = arb(3) / (period**4 * (1 + b**period))
    for index, time in enumerate(gaps):
        near, far = b**(period - time - 1), b**(time - 1)
        for spin, orientation in enumerate((1, -1)):
            electric = 2 * factor * ((near + far) - orientation * (near - far))
            magnetic = factor * ((near + far) + orientation * (near - far))
            rows[spin][index] = [electric, magnetic, electric + magnetic]

    cosines = [(arb(2 * j) / period).cos_pi() for j in range(period // 2 + 1)]
    total = 1
    for i, j, k in combinations_with_replacement(range(len(cosines)), 3):
        if k == 0:
            continue
        labels = (i, j, k)
        permutations = 1 if i == k else (3 if i == j or j == k else 6)
        multiplicity = permutations * 2**sum(v != 0 and 2 * v != period for v in labels)
        total += multiplicity
        defects = [1 - cosines[v] for v in labels]
        half_squares = [(1 + cosines[v]) / 2 for v in labels]
        sine_squares = [v * (2 - v) for v in defects]
        w = sum(defects)
        electric = (w + 2) * sum(defects[a] * half_squares[basis]
                                 for a in range(3) for basis in range(3) if a != basis)
        magnetic = sum(sine_squares[a] * half_squares[basis]
                       for a in range(3) for basis in range(3) if a != basis)
        b = 1 + mass + w
        sinh_b = (w * (2 + w)).sqrt()
        gap = ((w + mass)**2 + sum(sine_squares)) / (2 * b)
        sinh_f = (gap * (2 + gap)).sqrt()
        boson = 1 / (1 + w + sinh_b)
        fermion = 1 / (1 + gap + sinh_f)
        scalar = (b - (1 + gap)) / sinh_f
        factor = arb(3 * multiplicity) / (
            2 * period**3 * b * sinh_b * (1 - boson**period) * (1 + fermion**period))
        for index, time in enumerate(gaps):
            bn, bf = boson**time, boson**(period - time)
            fn, ff = fermion**time, fermion**(period - time)
            x = (bn + bf) * (fn + ff)
            az = (bn + bf) * (fn - ff) * scalar
            mixed = 2 * magnetic * sinh_b / sinh_f * (bn - bf) * (fn - ff)
            for spin, orientation in enumerate((1, -1)):
                ee = electric * (x - orientation * az)
                bb = magnetic * (x + orientation * az)
                for probe, val in enumerate((ee, bb, ee + bb + mixed)):
                    rows[spin][index][probe] += factor * val
    assert total == period**3
    return rows


def short_squares(period, sign, degree):
    rows = fourier_squares(period, arb(sign) / 2592, degree)
    return [[[dyadic_interval(v) for v in row] for row in spin] for spin in rows]


def main():
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    ctx.prec = 240
    tolerance = Fraction(1, 2**32)
    for period in range(51, 73, 3):
        nodes = nodes_for(period)
        margins = []
        for sign in (-1, 1):
            inputs = short_squares(period, sign, len(nodes))
            assert all(lo > 0 for spin in inputs for row in spin for lo, hi in row)
            expanded = [[[(lo * (1 - tolerance), hi * (1 + tolerance)) for lo, hi in row]
                         for row in spin] for spin in inputs]
            numerator, determinant = enclose(period, nodes, expanded)
            margin = -numerator[1] if sign < 0 else numerator[0]
            assert margin > Fraction(2, 10**17)
            assert determinant[0] > Fraction(15, 10**14)
            margins.append((margin * 10**18) // 1)
        print(f"N={period} last_input_gap={3 + len(nodes)} numerator_margins_in_1e-18={margins}")


if __name__ == "__main__":
    main()
