"""Independent exterior-algebra check of the non-Wilson positive fixture.

Reviewer: ChatGPT GPT-6 Astra Pro, independent_review. Exact rational CPU
arithmetic; no imports from the author's verifier or physics extrapolation.
"""
from fractions import Fraction as F
import json

N = 12
TOP = (1 << N) - 1
ONE = {0: F(1)}


def add(*terms):
    result = {}
    for term in terms:
        for mask, value in term.items():
            result[mask] = result.get(mask, F(0)) + value
    return {mask: value for mask, value in result.items() if value}


def scale(a, factor):
    return {mask: factor * value for mask, value in a.items() if factor * value}


def multiply(a, b):
    result = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            swaps = sum((j & ((1 << k) - 1)).bit_count()
                        for k in range(N) if i & (1 << k))
            z = x * y * (-1 if swaps % 2 else 1)
            result[i | j] = result.get(i | j, F(0)) + z
    return {mask: value for mask, value in result.items() if value}


PAIRS = [{3 << (2 * j): F(1)} for j in range(6)]
SIGMA = add(*PAIRS)
OBS = [scale(p, -1) for p in PAIRS]


def density(coefficients):
    out = ONE
    for a, p in zip(coefficients, PAIRS):
        out = multiply(out, add(ONE, scale(p, -a)))
    return out


STATES = [([F(1)] * 6, F(1), F(1), F(0)),
          ([F(1), F(2), F(1), F(1), F(1), F(1)],
           F(1, 2), F(-1), F(1))]


def integral(which, mass_marks=0, gauge_marks=0):
    value = F(0)
    for a, weight, sign, energy in STATES:
        if which == "Z":
            source = ONE
        elif which == "s":
            source = scale(OBS[0], sign)
        elif which == "t":
            source = OBS[2]
        else:
            raise ValueError(which)
        integrand = multiply(source, density(a))
        for _ in range(mass_marks):
            integrand = multiply(integrand, SIGMA)
        value += weight * energy ** gauge_marks * integrand.get(TOP, F(0))
    return value


def main():
    assert all(density(a)[TOP] > 0 for a, _, _, _ in STATES)
    z, s, t = (integral(x) for x in ("Z", "s", "t"))
    sm, sb = -integral("s", 1), -integral("s", gauge_marks=1)
    tm, tb = -integral("t", 1), -integral("t", gauge_marks=1)
    assert (z, s, t, sm, sb, tm, tb) == (
        F(2), F(0), F(2), F(1, 2), F(1), F(19, 2), F(-1))
    wm, wb = sm / t, sb / t
    assert (wm, wb, wm - wb) == (F(1, 4), F(1, 2), F(-1, 4))
    j0_over_delta = -(integral("s", 1) - integral("s", gauge_marks=1)) / t
    assert j0_over_delta == wm - wb
    # For C=beta+m/2, the first derivative vanishes. Since s=s'=0,
    # W''=s''/t. Compute s'' by the full Grassmann mark (Sigma-E/2)^2.
    s2 = (integral("s", 2) - integral("s", 1, 1)
          + F(1, 4) * integral("s", gauge_marks=2))
    assert sm - F(1, 2) * sb == 0
    assert s2 / t == -F(3, 8)
    # Every pair contributes to Sigma. A spectator can cancel from the
    # Ward quotient while still contributing to the complete vacuum mark.
    whole_zm = -integral("Z", 1)
    assert whole_zm == F(23, 2)
    reduced_sigma = add(*PAIRS[:5])
    missing_pair_zm = -sum(weight * multiply(density(a), reduced_sigma).get(TOP, F(0))
                          for a, weight, _, _ in STATES)
    assert missing_pair_zm == F(19, 2)
    assert whole_zm - missing_pair_zm == 2
    print(json.dumps({
        "scope": "independent exact finite exterior algebra; not Wilson theory",
        "status": "PASS",
        "ordered_generators": N,
        "Z": str(z), "fixed_bare_beta_slope": str(wm),
        "coupling_response": str(wb), "fixed_C_slope": str(wm - wb),
        "half_m_coupling_second_derivative": str(s2 / t),
        "all_six_pair_mass_mark": str(whole_zm),
    }, indent=2))


if __name__ == "__main__":
    main()
