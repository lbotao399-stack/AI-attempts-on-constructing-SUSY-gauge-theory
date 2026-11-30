#!/usr/bin/env python3
"""Exact CPU algebra controls for the P10 actual-shell proof.

All arithmetic is Fraction or Q(sqrt(3)).  The atomic probability laws below
are algebra fixtures, NOT evaluations of a physical Wilson Haar integral.
The full twelve-spin/color fixture retains all 24 chi/eta generators by an
exact factorized exterior-algebra calculation.  No 2**24 enumeration is
claimed.  No GPU, optional package, random seed, or floating-point tolerance
is used.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import json


@dataclass(frozen=True)
class Q3:
    """a+b*sqrt(3), with exact rational a,b."""

    a: F = F(0)
    b: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "a", F(self.a))
        object.__setattr__(self, "b", F(self.b))

    @staticmethod
    def cast(x):
        return x if isinstance(x, Q3) else Q3(x)

    def __add__(self, other):
        y = self.cast(other)
        return Q3(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __rsub__(self, other):
        return self.cast(other) + -self

    def __mul__(self, other):
        y = self.cast(other)
        return Q3(self.a * y.a + 3 * self.b * y.b,
                  self.a * y.b + self.b * y.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = self.cast(other)
        d = y.a * y.a - 3 * y.b * y.b
        if not d:
            raise ZeroDivisionError
        return self * Q3(y.a / d, -y.b / d)

    def __bool__(self):
        return bool(self.a or self.b)

    def rational(self):
        assert self.b == 0
        return self.a


SQRT3 = Q3(0, 1)


def clean(p):
    return {m: c for m, c in p.items() if c}


def aadd(p, q):
    out = dict(p)
    for m, c in q.items():
        out[m] = out.get(m, 0) + c
    return clean(out)


def ascale(p, c):
    return clean({m: v * c for m, v in p.items()})


def exterior_sign(m, n):
    """Sign needed to sort the concatenation of two increasing words."""
    inversions = 0
    x = m
    while x:
        bit = x & -x
        inversions += (n & (bit - 1)).bit_count()
        x ^= bit
    return -1 if inversions % 2 else 1


def amul(p, q, exterior=False):
    out = {}
    for m, x in p.items():
        for n, y in q.items():
            if m & n:
                continue
            s = exterior_sign(m, n) if exterior else 1
            mn = m | n
            out[mn] = out.get(mn, 0) + s * x * y
    return clean(out)


def apow(p, n, exterior=False):
    out = {0: F(1)}
    for _ in range(n):
        out = amul(out, p, exterior)
    return out


def aexp(p, max_power, exterior=False):
    assert not p.get(0, 0)
    out = {0: F(1)}
    power = {0: F(1)}
    for k in range(1, max_power + 1):
        power = amul(power, p, exterior)
        out = aadd(out, ascale(power, F(1, factorial(k))))
    assert not amul(power, p, exterior)
    return out


def alog(p, max_power, exterior=False):
    assert p.get(0, 0) == 1
    q = aadd(p, {0: F(-1)})
    out = {}
    power = {0: F(1)}
    for k in range(1, max_power + 1):
        power = amul(power, q, exterior)
        out = aadd(out, ascale(power, F((-1) ** (k + 1), k)))
    assert not amul(power, q, exterior)
    return out


def padd(p, q):
    return [x + y for x, y in zip(p, q)]


def pscale(p, c):
    return [c * x for x in p]


def pmul(p, q):
    n = len(p) - 1
    out = [F(0)] * (n + 1)
    for i in range(n + 1):
        for j in range(n + 1 - i):
            out[i + j] += p[i] * q[j]
    return out


def pexp(p):
    assert p[0] == 0
    n = len(p) - 1
    power = [F(1)] + [F(0)] * n
    out = power[:]
    for k in range(1, n + 1):
        power = pmul(power, p)
        out = padd(out, pscale(power, F(1, factorial(k))))
    return out


def plog(p):
    assert p[0] == 1
    n = len(p) - 1
    q = p[:]
    q[0] = 0
    power = [F(1)] + [F(0)] * n
    out = [F(0)] * (n + 1)
    for k in range(1, n + 1):
        power = pmul(power, q)
        out = padd(out, pscale(power, F((-1) ** (k + 1), k)))
    return out


def sin_cos(n):
    sin = [F(0)] * (n + 1)
    cos = [F(0)] * (n + 1)
    for k in range(n + 1):
        if k % 2:
            sin[k] = F((-1) ** ((k - 1) // 2), factorial(k))
        else:
            cos[k] = F((-1) ** (k // 2), factorial(k))
    return sin, cos


def qmul(p, q):
    """Hamilton quaternions, represented by q0*I-i*qvec.sigma."""
    a, b, c, d = p
    e, f, g, h = q
    return (a * e - b * f - c * g - d * h,
            a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f,
            a * h + b * g - c * f + d * e)


QI = (F(1), F(0), F(0), F(0))
QB = [(F(0), F(1), F(0), F(0)),
      (F(0), F(0), F(1), F(0)),
      (F(0), F(0), F(0), F(1))]


def kernel_checks(negative):
    n = 8
    sin, cos = sin_cos(n)
    a = F(3, 2)
    w = (F(1, 2), F(-1, 2), F(-1, 2), F(-1, 2))
    assert sum(x * x for x in w) == 1
    c = pscale(padd(cos, sin), F(1, 2))
    for k in range(n + 1):
        q = (cos[k], sin[k], F(0), F(0))
        assert qmul(q, w)[0] == c[k]
    ell = pscale(c, a)
    ell[0] = 0
    direct = pexp(ell)
    ode = [F(1)] + [F(0)] * n
    for k in range(n):
        ode[k + 1] = a * sum(F(j + 1) * c[j + 1] * ode[k - j]
                             for j in range(k + 1)) / F(k + 1)
    assert direct == ode
    assert plog(direct) == ell

    ordered_coefficients = 0
    word_pattern = [0, 1, 2, 0, 2, 1, 0, 1]
    for size in range(1, 9):
        word = [QB[j] for j in word_pattern[:size]]
        ell_masks = {}
        for mask in range(1, 1 << size):
            product = QI
            for j in range(size):
                if mask & (1 << j):
                    product = qmul(product, word[j])
            ell_masks[mask] = a * qmul(product, w)[0]
        ell_masks = clean(ell_masks)
        exp_masks = aexp(ell_masks, size)

        @lru_cache(None)
        def partitions(mask):
            if mask == 0:
                return F(1)
            first = mask & -mask
            rest = mask ^ first
            result = F(0)
            sub = rest
            while True:
                result += ell_masks.get(first | sub, 0) * partitions(rest ^ sub)
                if sub == 0:
                    break
                sub = (sub - 1) & rest
            return result

        for mask in range(1 << size):
            assert exp_masks.get(mask, 0) == partitions(mask)
            ordered_coefficients += 1
        assert alog(exp_masks, size) == ell_masks
    l12 = a * qmul(qmul(QB[0], QB[1]), w)[0]
    l21 = a * qmul(qmul(QB[1], QB[0]), w)[0]
    assert l12 == F(3, 4) and l21 == F(-3, 4)
    assert l12 - l21 == a
    negative["commuting_ordered_gauge_marks"] = l12 != l21
    return {"single_direction_series_order": 8,
            "single_direction_coefficients_checked": 9,
            "ordered_quaternion_word_lengths": list(range(1, 9)),
            "ordered_multivariate_coefficients_checked": ordered_coefficients,
            "ordered_swap_log_jet": [str(l12), str(l21)],
            "kernel_ratio_series": [str(v) for v in direct]}


def response(p, scores, second):
    mean = sum(x * s for x, s in zip(p, scores))
    moment = sum(x * s * s for x, s in zip(p, scores))
    seagull = sum(x * s for x, s in zip(p, second))
    return -seagull - moment + mean * mean


def normalized_checks(negative):
    n = 8
    sin, cos = sin_cos(n)
    a = F(3, 2)
    laws = [F(1, 3), F(2, 3)]
    c = [pscale(padd(cos, sin), F(1, 2)),
         pscale(padd(cos, pscale(sin, -1)), F(1, 2))]
    kernels = []
    for v in c:
        ell = pscale(v, a)
        ell[0] = 0
        kernels.append(pexp(ell))
    z = [sum(laws[i] * kernels[i][k] for i in range(2)) for k in range(n + 1)]
    actual = -2 * plog(z)[2]
    scores = [F(3, 4), F(-3, 4)]
    second = [F(-3, 4), F(-3, 4)]
    identity = response(laws, scores, second)
    assert actual == identity == F(1, 4)
    mean = sum(p * s for p, s in zip(laws, scores))
    second_moment = sum(p * s * s for p, s in zip(laws, scores))
    expected_seagull = sum(p * s for p, s in zip(laws, second))
    negative["omitting_seagull"] = -second_moment + mean * mean != actual
    negative["omitting_variance"] = -expected_seagull != actual
    negative["omitting_normalized_denominator_term"] = -expected_seagull - second_moment != actual

    # Sharp TV control for same-law positive reweighting, L=1,U=9.
    reference = [F(3, 4), F(1, 4)]
    ratio = [F(1), F(9)]
    denominator = sum(p * r for p, r in zip(reference, ratio))
    tilted = [p * r / denominator for p, r in zip(reference, ratio)]
    tv = sum(abs(p - q) for p, q in zip(reference, tilted)) / 2
    assert denominator == 3 and tilted == [F(1, 4), F(3, 4)] and tv == F(1, 2)
    assert tv == F(3 - 1, 3 + 1)
    negative["dropping_reweighting_denominator"] = sum(p * r for p, r in zip(reference, ratio)) != 1
    checked = 0
    ratios = [F(1), F(3), F(9)]
    scan_scores = [F(-3, 2), F(1, 2), F(3, 2)]
    scan_second = [F(3, 2), F(-3, 2), F(1, 2)]
    for i in range(13):
        for j in range(13 - i):
            p = [F(i, 12), F(j, 12), F(12 - i - j, 12)]
            den = sum(x * r for x, r in zip(p, ratios))
            q = [x * r / den for x, r in zip(p, ratios)]
            eps = sum(abs(x - y) for x, y in zip(p, q)) / 2
            assert eps <= F(1, 2)
            hdiff = abs(response(p, scan_scores, scan_second) - response(q, scan_scores, scan_second))
            assert hdiff <= eps * (2 * a + 4 * a * a)
            checked += 1

    # Exact extrema of the single-link positive-mixture envelope.
    small_a = F(1, 4)
    minimum_small = response([F(1)], [F(0)], [small_a])
    assert minimum_small == -small_a
    sharp_a = F(5, 6)
    scalar = F(-3, 5)
    vector = F(4, 5)
    assert scalar * scalar + vector * vector == 1
    minimum_large = response([F(1, 2), F(1, 2)],
                             [sharp_a * vector, -sharp_a * vector],
                             [-sharp_a * scalar, -sharp_a * scalar])
    assert minimum_large == -sharp_a * sharp_a - F(1, 4) == F(-17, 18)
    maximum = response([F(1)], [F(0)], [-sharp_a])
    assert maximum == sharp_a
    return {"normalized_log_series_order": 8,
            "seagull_variance_hessian": str(actual),
            "same_law_tv_sharp_fixture": {"L": "1", "U": "9", "normalizer": "3", "tv": str(tv)},
            "rational_reweighting_simplex_points_checked": checked,
            "positive_single_link_extrema": {"a_1_4_min": str(minimum_small),
                                             "a_5_6_min": str(minimum_large),
                                             "a_5_6_max": str(maximum)},
            "scope": "Atomic algebra controls; no physical Haar expectation was evaluated."}


def pair_polynomial(g, sign, omit_contact=False, omit_mixed=False, mixed_factor=SQRT3):
    """Order chi0,chi1,eta0,eta1; physical Q=I and G=gI."""
    out = {3: Q3((-3 + 3 * g) * sign)}
    if not omit_mixed:
        out[5] = -mixed_factor * g
        out[10] = -mixed_factor * g
    if not omit_contact:
        out[12] = Q3(sign * g)
    return clean(out)


def pair_b(sign):
    return {3: Q3(3 * sign), 5: -SQRT3, 10: -SQRT3, 12: Q3(sign)}


def lift_pair(poly, pair):
    slots = [2 * pair, 2 * pair + 1, 12 + 2 * pair, 12 + 2 * pair + 1]
    out = {}
    for mask, value in poly.items():
        target = sum(1 << slots[j] for j in range(4) if mask & (1 << j))
        out[target] = value
    return out


def source_checks(negative):
    signs = [1, -1] * 3
    local_identities = 0
    for sign in [1, -1]:
        b = pair_b(sign)
        assert not amul(b, b, exterior=True)
        p0 = {3: Q3(-3 * sign)}
        for g in [F(1), F(1, 2), F(1, 4)]:
            p = pair_polynomial(g, sign)
            e = aexp(p, 2, exterior=True)
            assert e[15].rational() == -3 * g
            factorized = amul(aexp(p0, 2, exterior=True),
                              aadd({0: Q3(1)}, ascale(b, g)), exterior=True)
            assert {k: Q3.cast(v) for k, v in e.items()} == {k: Q3.cast(v) for k, v in factorized.items()}
            local_identities += 1

    lifted = [lift_pair(pair_b(s), i) for i, s in enumerate(signs)]
    for b in lifted:
        assert not amul(b, b, exterior=True)
    pair_commutations = 0
    for i, j in combinations(range(6), 2):
        assert amul(lifted[i], lifted[j], exterior=True) == amul(lifted[j], lifted[i], exterior=True)
        pair_commutations += 1

    g = F(1, 2)
    expected_quartic = -3 * g
    no_contact = aexp(pair_polynomial(g, 1, omit_contact=True), 2, exterior=True)[15].rational()
    no_mixed = aexp(pair_polynomial(g, 1, omit_mixed=True), 2, exterior=True)[15].rational()
    wrong_mixed = aexp(pair_polynomial(g, 1, mixed_factor=Q3(1)), 2, exterior=True)[15].rational()
    negative["dropping_eta_eta_contact"] = no_contact != expected_quartic
    negative["dropping_eta_chi_contact"] = no_mixed != expected_quartic
    negative["changing_physical_sqrt3"] = wrong_mixed != expected_quartic

    # B_i are six commuting square-zero elements in the actual 24-generator
    # exterior algebra.  The following 64-element quotient proves the full
    # factorized identity after substitution of those exact B_i, without a
    # misleading claim to have enumerated all 2**24 monomials.
    probs = [F(1, 3), F(2, 3)]
    gs = [F(1, 2), F(1, 4)]
    moments = [sum(p * x ** k for p, x in zip(probs, gs)) for k in range(7)]
    assert moments[0] == 1
    mixture = {mask: moments[mask.bit_count()] for mask in range(64)}
    log_mixture = alog(mixture, 6)
    cumulants = [F(0)] * 7
    for n in range(1, 7):
        cumulants[n] = moments[n] - sum(F(comb(n - 1, j - 1)) * cumulants[j] * moments[n - j]
                                           for j in range(1, n))
    for mask in range(1, 64):
        assert log_mixture.get(mask, 0) == cumulants[mask.bit_count()]
    assert aexp(log_mixture, 6) == mixture
    bsum = {1 << j: F(1) for j in range(6)}
    assert apow(bsum, 6) == {63: F(factorial(6))}
    assert not apow(bsum, 7)
    assert cumulants[2] == F(1, 72)
    assert cumulants[6] != 0
    w = ascale(log_mixture, -1)
    w = aadd(w, ascale(bsum, moments[1]))
    assert all(mask.bit_count() >= 2 for mask in w)
    assert w[63] == -cumulants[6]
    # The chi-only highest coefficient of product_i B_i is prod_i(3*s_i).
    product_chi = F(1)
    for sign in signs:
        product_chi *= 3 * sign
    assert product_chi == -729
    high_chi_coefficient = product_chi * w[63]
    negative["keeping_only_low_source_cumulants"] = high_chi_coefficient != 0

    pf_c = F(1)
    for sign in signs:
        pf_c *= sign
    assert pf_c == -1
    normalizations = []
    for lam in [F(1), F(2), F(4)]:
        g = 1 / lam
        f = (lam / 3) ** 6
        chi_body = F(1)
        saturated = F(1)
        for sign in signs:
            exp_p = aexp(pair_polynomial(g, sign), 2, exterior=True)
            chi_body *= Q3.cast(exp_p.get(3, 0)).rational()
            saturated *= Q3.cast(exp_p[15]).rational()
        integrated_body = f * chi_body / pf_c
        integrated_saturated = f * saturated / pf_c
        assert integrated_body == (lam - 1) ** 6
        assert integrated_saturated == -1
        if lam == 1:
            assert integrated_body == 0 and integrated_saturated != 0
        if lam == 2:
            missing_normalizer = lam ** 6 * chi_body / pf_c
            assert missing_normalizer == 3 ** 6 * integrated_body
            negative["dropping_physical_3_power_normalization"] = missing_normalizer != integrated_body
            negative["dropping_oriented_charge_pfaffian_sign"] = f * saturated != integrated_saturated
        normalizations.append({"lambda": str(lam), "physical_prefactor": str(f),
                               "integrated_body": str(integrated_body),
                               "fully_saturated_eta_coefficient": str(integrated_saturated)})
    return {"spin_color_coordinates": 12, "retained_generators": 12,
            "original_source_generators": 12, "total_generators": 24,
            "charge_pair_signs": signs, "charge_pfaffian": str(pf_c),
            "local_four_generator_exponent_identities_checked": local_identities,
            "disjoint_even_pair_commutations_checked": pair_commutations,
            "square_zero_factor_ring_coefficients_checked": 64,
            "full_exterior_2_power_24_enumerated": False,
            "proof_method": "Six exact disjoint four-generator pair identities and a 64-coefficient square-zero-factor identity, substituted into the full 24-generator exterior algebra.",
            "moments_g": [str(x) for x in moments],
            "cumulants_g_orders_1_to_6": [str(x) for x in cumulants[1:]],
            "variance": str(cumulants[2]),
            "W_degree_12_B1_through_B6_coefficient": str(w[63]),
            "W_degree_12_all_chi_coefficient": str(high_chi_coefficient),
            "normalization_and_saturation": normalizations,
            "scope": "Full-spin/color Gaussian and mixture algebra fixture; not a physical gauge integral or a claim that Q=I is the ratio-three lattice block."}


def signed_checks(negative):
    sin, _ = sin_cos(8)
    cases = []
    a = F(3, 2)
    for eps in [F(1, 2), F(1, 4), F(1, 10)]:
        plus = pexp(pscale(sin, a))
        minus = pexp(pscale(sin, -a))
        z = pscale(padd(plus, pscale(minus, -(1 - eps))), 1 / eps)
        hessian = -2 * plog(z)[2]
        tau = (2 - eps) / eps
        expected = 4 * a * a * (1 - eps) / (eps * eps)
        assert hessian == expected == a * a * (tau * tau - 1)
        assert response([1 / eps, -(1 - eps) / eps], [a, -a], [F(0), F(0)]) == hessian
        cases.append({"epsilon": str(eps), "tau": str(tau), "hessian": str(hessian)})
    negative["using_positive_variance_for_signed_law"] = F(cases[0]["hessian"]) > a
    # Exactly zero integrated body, but a nonzero source coefficient.
    zero_body_full = aadd({0: F(1), 3: F(1)}, {0: F(-1)})
    assert zero_body_full == {3: F(1)}
    # A pointwise zero-body atom may also coexist with a nonzero integrated
    # body.  Raw-polynomial integration must keep its saturated coefficient.
    raw_zero_atom = {3: F(1)}
    raw_nonzero_atom = {0: F(1)}
    full = aadd(raw_zero_atom, raw_nonzero_atom)
    assert full == {0: F(1), 3: F(1)}
    assert alog(full, 1) == {3: F(1)}
    negative["discarding_pointwise_zero_body_saturation"] = raw_nonzero_atom != full
    return {"signed_two_atom_cases": cases,
            "zero_integrated_body_retained_source": "xi0*xi1",
            "pointwise_zero_body_atom_retained_source": "xi0*xi1",
            "scope": "Signed atomic algebra control. It is not evidence that the physical Wilson conditional law has these atoms."}


def constant_checks():
    eh, ep = F(5, 4), F(6, 5)
    d = 2 - eh
    t = eh / d
    q = t * (ep - 1)
    assert d == F(3, 4) and t == F(5, 3) and q == F(1, 3)
    assert eh * ep == F(3, 2) < 2
    return {"exp_H": str(eh), "exp_p": str(ep), "body_margin": str(d),
            "complex_conditional_tv_cap": str(t), "q": str(q),
            "body_log_cap": "log(4/3)", "full_source_log_cap": "log(3/2)",
            "generated_interaction_cap": "log(3/2)-(5/3)*log(6/5)",
            "scope": "Exact rational evaluation of the stated analytic majorant parameters; logarithm identities are symbolic."}


def main():
    negative = {}
    report = {"schema": "shaoyang-p10-shell-exact-v1",
              "arithmetic": "Python standard library Fraction and Q(sqrt(3)); no floating-point tolerances",
              "kernel": kernel_checks(negative),
              "normalized_response": normalized_checks(negative),
              "complete_sources": source_checks(negative),
              "signed_denominator": signed_checks(negative),
              "explicit_neighborhood": constant_checks()}
    assert all(negative.values())
    report["negative_controls"] = {"count": len(negative), "all_detected": True,
                                   "detected": negative}
    report["result"] = "PASS"
    report["scope"] = [
        "Exact finite algebra verification of kernel differentiation, full source contacts, generated interactions, and signed-normalizer costs.",
        "No actual Wilson Haar integration, lattice Monte Carlo, thermodynamic limit, cross-scale theorem, or independent proof acceptance is claimed.",
        "The separate lattice-rank supplement, if supplied by the parent packet, has its own distinct script and scope."
    ]
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
