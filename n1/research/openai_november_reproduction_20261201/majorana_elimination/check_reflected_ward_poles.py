"""Exact fixtures for the reflected Ward sign character and the two-field Haar integral."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod


PLANES = ("EE", "EB", "BE", "BB")


def projected_slopes(spin, marked_plane, reflected):
    """Extract the eight-sign character after both full-orbit centered clocks."""
    full = [F(0), F(0)]
    mixing = [F(0), F(0)]
    for signs in product((-1, 1), repeat=8):
        character = prod(signs)
        for clock_sign in (-1, 1):
            for i, plane in enumerate(PLANES):
                # Proper subcharacters exercise cancellation at BOTH clocks.
                value = signs[i] * (i + 1) + signs[(i + 1) % 8] * clock_sign
                if plane == marked_plane and clock_sign == 1:
                    value += character
                weight = F(clock_sign * character * value, 2 * 256)
                full[0] += weight
                full[1] += spin * weight
                sink = plane[1] if reflected else plane[0]
                if sink == "E":
                    mixing[0] += weight
                    mixing[1] += spin * weight
    return full, mixing


def ordered(first, second):
    d, tau = first
    other = second[1]
    return (d[1] - 2*tau[1])*other[0] - (d[0] - 2*tau[0])*other[1]


def check_character():
    rows = {(plane, spin, flip): projected_slopes(spin, plane, flip)
            for plane, spin, flip in product(("BB", "EB"), (-1, 1), (False, True))}
    for u, v in product((-1, 1), repeat=2):
        def numerator(left, right):
            first, second = rows["BB", u, left], rows["EB", v, right]
            return (ordered(first, second) + ordered(second, first)) / 2

        before = numerator(False, False)
        after = numerator(True, True)
        assert before == F(u - v, 8) and after == 0
        assert (before + after) / 2 == F(u - v, 16)
        assert sum(numerator(i, j) for i, j in product((False, True), repeat=2)) / 4 == before/2


def check_gram_scaling():
    # Scale the three Gram entries toward I. Test the squared density ratio
    # (the square removes radicals) and the squared measure Jacobian.
    for a, b, c, s in product((F(1, 5), F(3, 4)), (F(1, 4), F(4, 5)),
                               (F(-1, 7), F(1, 8)), (F(2, 9), F(7, 8))):
        assert a*b > c*c
        aa, bb, cc = 1 - s + s*a, 1 - s + s*b, s*c
        assert (aa - 1 + s)*(bb - 1 + s) - cc**2 == s**2 * (a*b - c**2) > 0
        density_ratio_squared = (1-a)*(1-b) / ((1-aa)*(1-bb))
        assert s**6 * density_ratio_squared == s**4
        assert ((aa-1+s)/s, (bb-1+s)/s, cc/s) == (a, b, c)

    for cells in (1, 2, 7, 36**4 // 81):
        h = F(7, 8) ** (2*cells)
        j = h / (1-h)
        # Check both branches off the fixed hypersurface; no floating powers.
        outer = (1+h)/2
        inner = h*(1-outer)/(1-h)
        assert 0 < inner < h < outer < 1
        assert 1 - inner / j == outer


def check_center_green():
    # Centered Green column, determined independently by the radial
    # difference equation on the five distance shells of the 3^4 cell.
    shells = [comb(4, d)*2**d for d in range(5)]
    values = [F(0)]
    for d in range(4):
        rhs = (d == 0) - F(1, 81)
        inward = d*(values[d] - values[d-1])
        values.append(values[d] - (2*rhs-inward)/(2*(4-d)))
    assert 2*(values[4]-values[3]) == -F(1, 81)
    mean = sum(n*x for n, x in zip(shells, values))/81
    assert values[0] - mean == F(208, 729)
    assert 208 < 15**2 and 2 + 81*(4+F(15, 27))**2 == 1683 < 1728
    assert F(1, 1728)-F(1, 2592) == F(1, 5184)


def marked_fixture(first_sign, second_sign):
    return 3*first_sign*second_sign - 2*first_sign + 5*second_sign + 7


def check_signed_orbits():
    # Two exterior orbits, nonconstant Jacobian-weighted vacuum across
    # representatives, two private center signs, both Pfaffian signs and a zero.
    abs_total = raw_total = pooled_total = F(0)
    for outside_pf, inside_pf, outer_tilt, inner_tilt in (
        (-2, 5, (F(2), F(1, 3)), (F(1, 4), F(3))),
        (0, 3, (F(4), F(1, 5)), (F(2), F(5, 2))),
    ):
        orbit_abs = orbit_raw = F(0)
        for density, pf, tilts in ((F(5, 7), outside_pf, outer_tilt),
                                   (F(2, 7), inside_pf, inner_tilt)):
            weights = [(tilt + 1/tilt)/2 for tilt in tilts]
            expectations = [(tilt - 1/tilt)/(tilt + 1/tilt) for tilt in tilts]
            analytic_raw = prod(weights)*marked_fixture(*expectations)
            analytic_abs = prod(weights)*abs(pf)
            raw = volume = F(0)
            for i, j in product((-1, 1), repeat=2):
                weight = tilts[0]**i * tilts[1]**j / 4
                raw += weight*marked_fixture(i, j)
                volume += weight*abs(pf)
            assert (raw, volume) == (analytic_raw, analytic_abs)
            orbit_raw += density*analytic_raw
            orbit_abs += density*analytic_abs
            raw_total += density*raw
            abs_total += density*volume
        j = F(2, 5)
        assert j == F(2, 7) / F(5, 7)
        w_out, w_in = (prod((t+1/t)/2 for t in tilts) for tilts in (outer_tilt, inner_tilt))
        marked_out, marked_in = (marked_fixture(*[(t-1/t)/(t+1/t) for t in tilts])
                                 for tilts in (outer_tilt, inner_tilt))
        reading = (w_out*marked_out + j*w_in*marked_in)/(w_out*abs(outside_pf) + j*w_in*inside_pf)
        assert reading == orbit_raw/orbit_abs
        pooled_total += orbit_abs*reading
    assert pooled_total/abs_total == raw_total/abs_total


if __name__ == "__main__":
    check_character()
    check_gram_scaling()
    check_center_green()
    check_signed_orbits()
    print("Both centered clocks, four spin pairs, simultaneous and independent reflections passed.")
    print("Haar Gram rescaling, inward/outward Jacobians, exact Neumann diagonal 208/729 passed.")
    print("Explicit center sums and two-orbit signed expectations passed, including a zero Pfaffian.")
