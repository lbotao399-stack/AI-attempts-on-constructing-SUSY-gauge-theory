"""Compare the integrated force-power polynomials with exact SU(2) Haar coefficients."""

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, prod

from pathlib import Path
from runpy import run_path

haar_helpers = run_path(str(Path(__file__).with_name("verify_temporal_gauge_force_contact.py")))
character = haar_helpers["character"]
rotated_moment = haar_helpers["rotated_moment"]


def add_scaled(result, polynomial, scale):
    if len(result) < len(polynomial):
        result.extend([0] * (len(polynomial) - len(result)))
    for degree, coefficient in enumerate(polynomial):
        result[degree] += scale * coefficient


@lru_cache(None)
def integrated_polynomial(a, b, casimir):
    if b == 0:
        return (0,) * a + (1,)
    j = b - 1
    result = []
    terms = [
        (4 * j + 3, a + 1, j),
        (-2 * j * (2 * j + 1), a + 2, j - 1),
        (2 * j * (2 * a + 1) + 3 * a - casimir, a, j),
        (-2 * a, a - 1, b),
        (-a * (a - 1), a - 2, b),
    ]
    for scale, lower_a, lower_b in terms:
        if scale:
            add_scaled(result, integrated_polynomial(lower_a, lower_b, casimir), scale)
    return tuple(result)


def verify():
    count = 0
    for spin in range(3):
        coefficients = character(spin)
        casimir = 4 * spin * (spin + 1)
        for a in range(3):
            for b in range(7):
                polynomial = integrated_polynomial(a, b, casimir)
                assert polynomial[-1] == prod(range(1, 2 * b + 2, 2))
                for n in range(41):
                    lhs = Fraction()
                    if n >= a + 2 * b:
                        lhs = sum(
                            (-1)**h * comb(b, h) * rotated_moment(n - 2 * b + 2 * h, coefficients)
                            for h in range(b + 1)
                        ) / factorial(n - a - 2 * b)
                    rhs = sum(
                        coefficient * rotated_moment(n, coefficients) / factorial(n - k)
                        for k, coefficient in enumerate(polynomial) if n >= k
                    )
                    assert lhs == rhs, (spin, a, b, n, lhs, rhs)
                    count += 1
    print(f"{count} exact mixed radial-force coefficient equalities passed.")


if __name__ == "__main__":
    verify()
