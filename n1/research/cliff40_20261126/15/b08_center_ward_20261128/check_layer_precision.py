"""Replay the finite Wilson-layer precision bound and an exact shared-link Haar integral."""
import argparse
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import sys

checks = (Path(__file__).resolve().parent.parent / "b08_physical_conditioning_20261128"
          / "conditioning_checks")
sys.path.insert(0, str(checks))
from verify_exact_conditioning_engine import add, constant, integrate_haar, multiply, scale, variable


def certified_precision(side, extra_degree):
    if side < 36 or side % 3 or extra_degree < 0:
        raise ValueError("Use a multiple of three >= 36 and a nonnegative extra degree.")
    volume = side ** 3
    log_ceiling = (side - 1).bit_length()
    units = volume * log_ceiling

    # The radial one-link bound implies lambda_0 >= 2^(-2L).
    assert log_ceiling >= 6 and 256**2 * log_ceiling**3 <= 2**(4 * log_ceiling)
    assert 150 * volume + 2 * log_ceiling * (3 * volume + 3) <= 32 * units
    assert 300 * volume <= 50 * units
    degree = 512 * units + extra_degree
    loss_bits = 3 * degree - 168 * units
    # Powers of 2^(VL) for the multiplicative prefactors in (3), (4).
    ordinary_row = 2 * 50 + 4 * 32
    vacuum_error = 2 + 2 * 50 + 2 * 32
    trace_error = 2 + max(1 + ordinary_row, 1 + 3 * 50 + 5 * 32)
    assert (ordinary_row, vacuum_error, trace_error) == (228, 166, 313)
    normalized_error = 2 + max(trace_error, ordinary_row + vacuum_error)
    product_error = 3 + (ordinary_row + 1) + normalized_error
    assert normalized_error == 396 and product_error == 628
    assert loss_bits - product_error * units >= 730 * units + 3 * extra_degree
    return degree, 730 * units + 3 * extra_degree


def shared_link_checks():
    # Two incident plaquettes with the other links frozen. Their half-traces
    # are q0 and (3 q0 + 4 q1)/5 on the same Haar quaternion.
    beta = Fraction(7, 5)
    offset = 2 * beta
    direction = (8 * beta / 5, 4 * beta / 5)
    norm_squared = sum(x*x for x in direction)
    variables = [variable(i, 4) for i in range(2)]
    y = add(constant(offset, 4), *(scale(v, x) for v, x in zip(variables, direction)))
    term = constant(1, 4)
    polynomial = term
    for degree in range(9):
        if degree:
            term = scale(multiply(term, y), Fraction(1, degree))
            polynomial = add(polynomial, term)
        scalar = Fraction()
        marked = [Fraction(), Fraction()]
        # Rotational invariance gives the even projection moment Catalan(k)/4^k.
        # A derivative of the integrated Taylor polynomial of degree d+1
        # gives the independent q_i insertion for degree d.
        for j in range(degree + 2):
            for k in range(j // 2 + 1):
                moment = Fraction(comb(2*k, k), (k+1) * 4**k)
                coefficient = Fraction(comb(j, 2*k), factorial(j)) * offset**(j-2*k) * moment
                if j <= degree:
                    scalar += coefficient * norm_squared**k
                if k:
                    for i, x in enumerate(direction):
                        marked[i] += coefficient * 2*k*x * norm_squared**(k-1)
        def integral(p):
            return integrate_haar(p, links=1, parameters=0).get((), Fraction())
        assert integral(polynomial) == scalar
        for variable_i, expected in zip(variables, marked):
            assert integral(multiply(variable_i, polynomial)) == expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--side", type=int, default=36)
    parser.add_argument("--extra-degree", type=int, default=0)
    args = parser.parse_args()
    shared_link_checks()
    degree, bits = certified_precision(args.side, args.extra_degree)
    print(f"N={args.side}, total degree per layer={degree}, signed-product error <= 2^(-{bits}).")
    print("27 exact shared-link Haar checks passed. The full Ward integrals were not evaluated.")
