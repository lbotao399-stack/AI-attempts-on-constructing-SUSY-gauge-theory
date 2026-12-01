#!/usr/bin/env python3
"""Exact finite replay of mass transport and its complete source polynomial.

No floating-point arithmetic, numerical quadrature, or external packages.
The direct Grassmann calculation retains eight original Majorana coordinates,
eight retained coordinates, and eight original source coordinates.
"""

from fractions import Fraction as F
import json
from math import comb, isqrt


def add(*polys):
    out = {}
    for poly in polys:
        for mask, coeff in poly.items():
            out[mask] = out.get(mask, F(0)) + coeff
    return {mask: coeff for mask, coeff in out.items() if coeff}


def scale(poly, coeff):
    return {mask: coeff * value for mask, value in poly.items() if coeff * value}


def mul(left, right):
    out = {}
    for a, x in left.items():
        for b, y in right.items():
            if a & b:
                continue
            inversions = 0
            bits = a
            while bits:
                bit = bits & -bits
                inversions += (b & (bit - 1)).bit_count()
                bits -= bit
            mask = a | b
            out[mask] = out.get(mask, F(0)) + (-1 if inversions % 2 else 1) * x * y
    return {mask: coeff for mask, coeff in out.items() if coeff}


def exp_nilpotent(poly):
    assert 0 not in poly
    out = {0: F(1)}
    term = {0: F(1)}
    order = 0
    while term:
        order += 1
        term = scale(mul(term, poly), F(1, order))
        out = add(out, term)
    return out


def var(index):
    return {1 << index: F(1)}


def product(polys):
    out = {0: F(1)}
    for poly in polys:
        out = mul(out, poly)
    return out


def integrate_pairs(poly, indices):
    """The fine variables are last; each canonical oriented pair costs -1."""
    assert len(indices) % 2 == 0
    mask = sum(1 << index for index in indices)
    sign = -1 if (len(indices) // 2) % 2 else 1
    return {key ^ mask: sign * value for key, value in poly.items() if key & mask == mask}


def blocked_mass(b, m):
    return 2 * b * m / (2 + (b - 1) * m)


def pair_integrand(pair, b, m):
    c = F(b - 1, 2 * b)
    root_b = isqrt(b)
    assert root_b * root_b == b
    mean = F(1, root_b)
    eta1, eta2 = var(2 * pair), var(2 * pair + 1)
    chi1, chi2 = var(8 + 2 * pair), var(9 + 2 * pair)
    lam1, lam2 = var(16 + 2 * pair), var(17 + 2 * pair)
    exponent = add(
        scale(mul(add(chi1, scale(lam1, -mean)),
                  add(chi2, scale(lam2, -mean))), -1 / c),
        scale(mul(lam1, lam2), -m),
        mul(eta1, lam1), mul(eta2, lam2),
    )
    return scale(exp_nilpotent(exponent), c)


def claimed_pair(pair, b, m):
    c = F(b - 1, 2 * b)
    root_b = isqrt(b)
    assert root_b * root_b == b
    mean = F(1, root_b)
    eta1, eta2 = var(2 * pair), var(2 * pair + 1)
    chi1, chi2 = var(8 + 2 * pair), var(9 + 2 * pair)
    return add(
        {0: F(1, b) + c * m},
        scale(mul(chi1, chi2), -m),
        scale(mul(eta1, eta2), c),
        scale(add(mul(eta1, chi1), mul(eta2, chi2)), mean),
        scale(product([eta1, eta2, chi1, chi2]), -1),
    )


def check_mass_maps():
    checks = 0
    for j in range(1, 15):
        b = 3 ** j
        lower = F(-2, 5185 * b - 1)
        upper = F(2, 5183 * b + 1)
        assert blocked_mass(b, lower) == F(-1, 2592)
        assert blocked_mass(b, upper) == F(1, 2592)
        checks += 2
        for m in [lower, lower / 2, F(0), upper / 2, upper,
                  F(-1, 17 * b), F(1, 11 * b)]:
            d = blocked_mass(b, m)
            assert blocked_mass(3, d) == blocked_mass(3 * b, m)
            assert b * m == 2 * d / (2 - (1 - F(1, b)) * d)
            if m:
                assert 1 / d - F(b - 1, 2 * b) == 1 / (b * m)
            checks += 3 if m else 2
        for m in [2 * lower, lower - F(1, b * 100000),
                  upper + F(1, b * 100000), 2 * upper,
                  F(-3, b - 1), F(-4, b - 1)]:
            assert abs(blocked_mass(b, m)) > F(1, 2592)
            checks += 1
        resonance = F(-2, b - 1)
        assert resonance + F(2, b - 1) == 0
        assert F(1, b) + F(b - 1, 2 * b) * resonance == 0
        checks += 2
    return checks


def check_full_sources():
    cases = []
    for b, m in [(9, F(0)), (9, F(1, 29)), (9, F(-1, 41)),
                 (9, F(-2, 8)), (81, F(-2, 80)),
                 (6561, F(-2, 6560))]:
        full_integrand = product([pair_integrand(pair, b, m) for pair in range(4)])
        actual = integrate_pairs(full_integrand, list(range(16, 24)))
        claimed = product([claimed_pair(pair, b, m) for pair in range(4)])
        assert actual == claimed
        assert actual.get(0, F(0)) == (F(1, b) + F(b - 1, 2 * b) * m) ** 4
        # Integrating the retained field must give the original source Gaussian.
        actual_original = integrate_pairs(actual, list(range(8, 16)))
        original = product([
            add({0: m}, mul(var(2 * pair), var(2 * pair + 1)))
            for pair in range(4)
        ])
        assert actual_original == original
        assert actual.get((1 << 16) - 1, F(0)) == 1
        resonance = m == F(-2, b - 1)
        if resonance:
            assert 0 not in actual
            retained_only = {mask: coeff for mask, coeff in actual.items()
                             if mask & 255 == 0}
            assert retained_only == {((1 << 8) - 1) << 8: m ** 4}
            assert actual_original[0] == m ** 4 > 0
        cases.append({"b": b, "m": str(m), "resonance": resonance,
                      "integrand_coefficients": len(full_integrand),
                      "complete_output_coefficients": len(actual)})
    return cases


def check_counterterm():
    checks = 0
    quadratic = add(*[mul(var(2 * pair), var(2 * pair + 1)) for pair in range(6)])
    for m in [F(0), F(1, 2592), F(-1, 2592), F(7, 19)]:
        plus = exp_nilpotent(scale(quadratic, m))
        minus = exp_nilpotent(scale(quadratic, -m))
        assert mul(plus, minus) == {0: F(1)}
        checks += 1
        for radius in [F(1, 3), F(1), F(2)]:
            norm = sum(abs(coeff) * radius ** mask.bit_count()
                       for mask, coeff in plus.items())
            assert norm == (1 + abs(m) * radius ** 2) ** 6
            checks += 1
        for degree in range(7):
            coeff_norm = sum(abs(coeff) for mask, coeff in plus.items()
                             if mask.bit_count() == 2 * degree)
            assert coeff_norm == comb(6, degree) * abs(m) ** degree
            checks += 1
    return checks


def main():
    result = {
        "arithmetic": "fractions.Fraction; exact integer Grassmann masks",
        "mass_map_assertions": check_mass_maps(),
        "full_source_cases": check_full_sources(),
        "counterterm_assertions": check_counterterm(),
        "scope": "finite identities only; no interacting trajectory certified",
        "status": "PASS",
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
