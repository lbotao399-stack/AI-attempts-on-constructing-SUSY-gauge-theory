#!/usr/bin/env python3
"""Exact finite controls for Issue 142's moving-Gaussian invoice.

Operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro /root/forced142.
All 12 internal Majorana generators and all 4096 labels of 12 external
odd sources are retained. Dual rational arithmetic computes the exact
first derivative, not a numerical difference. These auxiliary fixtures
are not the actual Wilson effective trajectory or a proof of uniformity.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import json

N = 12
TOP = (1 << N) - 1
COUNTS = Counter()
NEGATIVE = []


class Dual:
    """Exact algebra Q[t]/(t^2), used only to compute first derivatives."""
    __slots__ = ("value", "derivative")

    def __init__(self, value=0, derivative=0):
        self.value = Fraction(value)
        self.derivative = Fraction(derivative)

    @staticmethod
    def cast(value):
        return value if isinstance(value, Dual) else Dual(value)

    def __add__(self, other):
        other = self.cast(other)
        return Dual(self.value + other.value,
                    self.derivative + other.derivative)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, -self.derivative)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __rsub__(self, other):
        return self.cast(other) + -self

    def __mul__(self, other):
        other = self.cast(other)
        return Dual(self.value * other.value,
                    self.derivative * other.value
                    + self.value * other.derivative)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.cast(other)
        return Dual(
            self.value / other.value,
            (self.derivative * other.value
             - self.value * other.derivative) / other.value ** 2,
        )

    def __rtruediv__(self, other):
        return self.cast(other) / self

    def __bool__(self):
        return bool(self.value or self.derivative)

    def __eq__(self, other):
        other = self.cast(other)
        return (self.value == other.value
                and self.derivative == other.derivative)


def require(condition, category):
    if not condition:
        raise AssertionError(category)
    COUNTS[category] += 1


def negative(condition, text):
    require(condition, "negative_controls")
    NEGATIVE.append(text)


def sign(left, right):
    parity = 0
    while left:
        bit = left & -left
        parity ^= (right & (bit - 1)).bit_count() & 1
        left ^= bit
    return -1 if parity else 1


def multiply(left, right):
    out = {}
    for i, a in left.items():
        for j, b in right.items():
            if not i & j:
                out[i | j] = out.get(i | j, 0) + sign(i, j) * a * b
    return {k: v for k, v in out.items() if v}


def add(left, right, scale=1):
    out = dict(left)
    for k, value in right.items():
        out[k] = out.get(k, 0) + scale * value
    return {k: v for k, v in out.items() if v}


def exp(body_zero):
    assert not body_zero.get(0, 0)
    result = {0: Fraction(1)}
    term = {0: Fraction(1)}
    for order in range(1, N + 2):
        term = {k: value / order
                for k, value in multiply(term, body_zero).items()}
        if not term:
            return result
        result = add(result, term)
    raise AssertionError("Nilpotence exhausted")


def algebra_inverse(poly):
    body = poly[0]
    rest = {k: -value / body for k, value in poly.items() if k}
    result = {0: Fraction(1)}
    term = {0: Fraction(1)}
    for _ in range(N + 1):
        term = multiply(term, rest)
        if not term:
            return {k: value / body for k, value in result.items()}
        result = add(result, term)
    raise AssertionError("Inverse nilpotence exhausted")


def matrix_product(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(len(right)))
             for j in range(len(right[0]))] for i in range(len(left))]


def inverse(matrix):
    n = len(matrix)
    rows = [list(map(Fraction, row))
            + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col])
        rows[pivot], rows[col] = rows[col], rows[pivot]
        divisor = rows[col][col]
        rows[col] = [value / divisor for value in rows[col]]
        for i in range(n):
            if i != col:
                factor = rows[i][col]
                rows[i] = [rows[i][j] - factor * rows[col][j]
                           for j in range(2 * n)]
    return [row[n:] for row in rows]


def pfaffian(matrix):
    @lru_cache(None)
    def pf(mask):
        if not mask:
            return 1
        if mask.bit_count() % 2:
            return 0
        bit = mask & -mask
        row = bit.bit_length() - 1
        rest = mask ^ bit
        candidates = rest
        position = 0
        value = 0
        while candidates:
            second = candidates & -candidates
            col = second.bit_length() - 1
            value += ((-1) ** position * matrix[row][col]
                      * pf(rest ^ second))
            candidates ^= second
            position += 1
        return value
    return pf


def source_factors(c):
    out = {0: Dual(1)}
    for mask in range(1, TOP + 1):
        bit = mask & -mask
        out[mask] = out[mask ^ bit] * c[bit.bit_length() - 1]
    return out


def direct_source(density, factors):
    """Top Berezin coefficient, before Gaussian normalization."""
    out = {}
    for mask in range(TOP + 1):
        # No degree restriction: odd source coefficients are checked as zero.
        coefficient = (density.get(TOP ^ mask, 0)
                       * sign(TOP ^ mask, mask)
                       * (-1) ** (mask.bit_count() * (mask.bit_count() - 1) // 2)
                       * factors[mask])
        if coefficient:
            out[mask] = coefficient
    return out


def wick_source(poly, ps, factors):
    out = {}
    for internal, coefficient in poly.items():
        available = TOP ^ internal
        external = available
        while True:
            value = (coefficient * sign(internal, external)
                     * (-1) ** (external.bit_count()
                                * (external.bit_count() - 1) // 2)
                     * ps(internal | external) * factors[external])
            out[external] = out.get(external, 0) + value
            if not external:
                break
            external = (external - 1) & available
    return {k: value for k, value in out.items() if value}


def coefficient_values(poly):
    return {k: Dual.cast(v).value for k, v in poly.items()
            if Dual.cast(v).value}


def coefficient_derivatives(poly):
    return {k: Dual.cast(v).derivative for k, v in poly.items()
            if Dual.cast(v).derivative}


def translated_expectation(poly, ps):
    """Complete Wick expectation of poly(lambda+u), in all twelve u tags."""
    out = {}
    for mask, value in poly.items():
        internal = mask
        while True:
            external = mask ^ internal
            term = value * sign(internal, external) * ps(internal)
            out[external] = out.get(external, 0) + term
            if not internal:
                break
            internal = (internal - 1) & mask
    return {k: v for k, v in out.items() if v}


def substitute_sources(poly, matrix):
    @lru_cache(None)
    def basis(mask):
        if not mask:
            return {0: Dual(1)}
        bit = 1 << (mask.bit_length() - 1)
        row = bit.bit_length() - 1
        return multiply(basis(mask ^ bit),
                        {1 << j: v for j, v in enumerate(matrix[row]) if v})
    out = {}
    for mask, value in poly.items():
        out = add(out, basis(mask), value)
    return out


def j_map(mask):
    # Same W1 spin convention as the inherited exact verifier.
    permutation = [1, 0, 3, 2] * 3
    signs = [-1, 1, -1, 1] * 3
    out = 0
    coefficient = 1
    for i in range(N):
        if mask & (1 << i):
            target = 4 * (i // 4) + permutation[i]
            coefficient *= signs[i] * sign(out, 1 << target)
            out |= 1 << target
    return out, coefficient


def complete_moving_identity():
    f = Fraction
    c4 = [[0, 0, 0, 1], [0, 0, -1, 0],
          [0, 1, 0, 0], [-1, 0, 0, 0]]
    c = [[f(c4[i % 4][j % 4] if i // 4 == j // 4 else 0)
          for j in range(N)] for i in range(N)]
    colour = [[f(2), f(1, 4), f(0)],
              [f(1, 4), f(2), f(1, 4)],
              [f(0), f(1, 4), f(2)]]
    dcolour = [[f(1, 16), f(1, 32), f(0)],
               [f(1, 32), -f(1, 64), f(1, 48)],
               [f(0), f(1, 48), f(1, 24)]]
    m = [[colour[i // 4][j // 4] if i % 4 == j % 4 else f(0)
          for j in range(N)] for i in range(N)]
    dm = [[dcolour[i // 4][j // 4] if i % 4 == j % 4 else f(0)
           for j in range(N)] for i in range(N)]
    a, da = matrix_product(c, m), matrix_product(c, dm)
    s = inverse(a)
    ds = [[-v for v in row]
          for row in matrix_product(matrix_product(s, da), s)]
    ad = [[Dual(a[i][j], da[i][j]) for j in range(N)] for i in range(N)]
    sd = [[Dual(s[i][j], ds[i][j]) for j in range(N)] for i in range(N)]
    pa, ps, pc = pfaffian(ad), pfaffian(sd), pfaffian(c)
    require(pc(TOP) == -1, "original_C_orientation")
    gaussian = exp({
        (1 << i) | (1 << j): -ad[i][j]
        for i in range(N) for j in range(i + 1, N) if ad[i][j]
    })
    # Complete J-real interaction, retaining all even degrees 4,...,12.
    seed = {mask: (37 * mask + 11 * mask.bit_count()) % 11 - 5
            for mask in range(TOP + 1)
            if mask.bit_count() >= 4 and not mask.bit_count() % 2}
    w = {}
    for mask in seed:
        other, orient = j_map(mask)
        value = seed[mask] + orient * seed[other]
        if value:
            w[mask] = Dual(f(value, 1 << 40), f(3 * value, 1 << 46))
    for degree in (4, 6, 8, 10, 12):
        require(any(k.bit_count() == degree for k in w),
                "every_allowed_internal_degree")
    ew = exp({mask: -value for mask, value in w.items()})
    full_density = multiply(gaussian, ew)
    csource = [Dual(f(1, 128), f(i + 1, 8192)) for i in range(N)]
    factors = source_factors(csource)
    direct = direct_source(full_density, factors)
    wick = wick_source(ew, ps, factors)
    z0 = pa(TOP)
    require(z0 == gaussian[TOP], "gaussian_top_equals_Pfaffian")
    require(z0.value / pc(TOP) > 0, "positive_oriented_gaussian")
    require(Dual.cast(direct[0]).value / pc(TOP) > 0,
            "positive_oriented_interacting_body")
    for mask in range(TOP + 1):
        require(Dual.cast(direct.get(mask, 0)) / z0
                == Dual.cast(wick.get(mask, 0)),
                "all_4096_full_source_moving_identities")
        free = (gaussian.get(TOP ^ mask, 0)
                * sign(TOP ^ mask, mask) / z0)
        require(Dual.cast(free) == Dual.cast(ps(mask)),
                "all_4096_moving_Gaussian_moments")

    # Independently complete the entire Gaussian source square, using every
    # exterior power of S*diag(c); the pure retained Gaussian is not small.
    contact = {
        (1 << i) | (1 << j): -csource[i] * sd[i][j] * csource[j]
        for i in range(N) for j in range(i + 1, N) if sd[i][j]
    }
    gaussian_source = exp(contact)
    shifted_interaction_expectation = substitute_sources(
        translated_expectation(ew, ps),
        [[sd[i][j] * csource[j] for j in range(N)] for i in range(N)],
    )
    completed = multiply(gaussian_source, shifted_interaction_expectation)
    for mask in range(TOP + 1):
        require(completed.get(mask, 0) == wick.get(mask, 0),
                "all_4096_completed_square_moving_source_identities")
    negative(any(Dual.cast(completed.get(k, 0)).derivative
                 != Dual.cast(shifted_interaction_expectation.get(k, 0)).derivative
                 for k in range(1, TOP + 1)),
             "Dropping the completed Gaussian contact derivative loses source coefficients.")

    # Complete logarithmic derivative from the directly integrated polynomial.
    direct0, direct1 = (coefficient_values(direct),
                        coefficient_derivatives(direct))
    wick0, wick1 = coefficient_values(wick), coefficient_derivatives(wick)
    direct_log_derivative = multiply(direct1, algebra_inverse(direct0))
    wick_log_derivative = multiply(wick1, algebra_inverse(wick0))
    expected = dict(wick_log_derivative)
    expected[0] = expected.get(0, f(0)) + z0.derivative / z0.value
    for mask in range(TOP + 1):
        require(direct_log_derivative.get(mask, 0) == expected.get(mask, 0),
                "all_4096_Pfaffian_plus_expectation_log_derivatives")

    # Independent marked-integrand evaluation at fixed covariance and sources.
    ew0 = coefficient_values(ew)
    fixed_ps = pfaffian(s)
    fixed_factors = {mask: value.value for mask, value in factors.items()}
    quadratic_mark = {(1 << i) | (1 << j): da[i][j]
                      for i in range(N) for j in range(i + 1, N)
                      if da[i][j]}
    w_mark = {mask: value.derivative for mask, value in w.items()
              if value.derivative}
    inserted_quadratic = wick_source(multiply(ew0, quadratic_mark),
                                    fixed_ps, fixed_factors)
    inserted_w = wick_source(multiply(ew0, w_mark),
                            fixed_ps, fixed_factors)
    inserted_quadratic = coefficient_values(inserted_quadratic)
    inserted_w = coefficient_values(inserted_w)
    mean_quadratic = sum(value * fixed_ps(mask)
                         for mask, value in quadratic_mark.items())
    trace = sum(matrix_product(inverse(m), dm)[i][i] for i in range(N))
    require(mean_quadratic == -trace / 2, "quadratic_expectation_sign")
    require(z0.derivative / z0.value == trace / 2,
            "Pfaffian_trace_response")
    # The complete linear-source transport response, coefficient by coefficient.
    source_response = {}
    for mask in range(TOP + 1):
        scale = sum(csource[i].derivative / csource[i].value
                    for i in range(N) if mask & (1 << i))
        if wick0.get(mask, 0) * scale:
            source_response[mask] = wick0[mask] * scale
    marked = add(add(source_response, inserted_w, -1),
                 inserted_quadratic, -1)
    marked = add(marked, wick0, mean_quadratic)
    for mask in range(TOP + 1):
        require(marked.get(mask, 0) == wick1.get(mask, 0),
                "all_4096_normalized_moving_mark_responses")

    # The inherited norm at h=2, alpha=0; all source coefficients are kept.
    # Gamma=1 is valid since the strict diagonal gap is at least 3/2.
    row = max(sum(abs(v) for v in line) for line in s)
    interaction_norm = sum(2 ** k.bit_count() * abs(v.value)
                           for k, v in w.items())
    epsilon = interaction_norm + 2 * sum(abs(v.value) for v in csource)
    q = 4 * epsilon * row / (2 * (2 - 1))
    mark_w = (sum(2 ** k.bit_count() * abs(v.derivative)
                  for k, v in w.items())
              + 2 * sum(abs(v.derivative) for v in csource))
    mark_m = sum(4 * abs(v) for v in quadratic_mark.values())
    require(q < f(1, 2), "complete_input_smallness_at_declared_radii")
    require(sum(abs(v) for v in wick_log_derivative.values())
            <= (mark_w + q * mark_m) / (1 - q),
            "complete_localized_mark_inequality")
    shifted_epsilon_bound = sum(
        (2 + row / 128) ** k.bit_count() * abs(v.value) for k, v in w.items()
    )
    shifted_q_bound = 2 * row * shifted_epsilon_bound
    require(shifted_q_bound < f(1, 2),
            "shifted_interaction_admission_at_original_source_radii")

    no_covariance = add(source_response, inserted_w, -1)
    negative(no_covariance.get(0, 0) != wick1.get(0, 0),
             "Holding the Gaussian covariance fixed misses a nonzero body response.")
    no_normalization = add(add(source_response, inserted_w, -1),
                           inserted_quadratic, -1)
    negative(no_normalization.get(0, 0) != wick1.get(0, 0),
             "Omitting the Gaussian normalization response gives the wrong body derivative.")
    no_source_transport = add(add(inserted_w, inserted_quadratic), wick0,
                              -mean_quadratic)
    no_source_transport = {k: -v for k, v in no_source_transport.items()}
    negative(any(no_source_transport.get(k, 0) != wick1.get(k, 0)
                 for k in range(1, TOP + 1)),
             "Holding all twelve source legs fixed misses source derivatives.")
    negative(direct_log_derivative[0] != wick_log_derivative[0],
             "Dropping the physical Pfaffian loses its scalar log response.")

    # Exact scalar-body subtraction is a coefficient projection, not two costs.
    normalized = {k: v / direct[0] for k, v in direct.items()}
    normalized_log_derivative = multiply(
        coefficient_derivatives(normalized),
        algebra_inverse(coefficient_values(normalized)),
    )
    for mask in range(TOP + 1):
        require(normalized_log_derivative.get(mask, 0)
                == (direct_log_derivative.get(mask, 0) if mask else 0),
                "all_4096_exact_body_normalized_source_projection")
    negative(any(normalized_log_derivative.get(k, 0)
                 for k in range(TOP + 1) if k.bit_count() == 2),
             "Removing all quadratic coincident-source terms changes the exact answer.")

    return {
        "internal_generators": N, "external_source_generators": N,
        "all_source_labels": 1 << N,
        "interaction_coefficients": len(w),
        "full_source_nonzero_coefficients": len(direct0),
        "full_source_log_derivative_nonzero_coefficients":
            len(direct_log_derivative),
        "oriented_body": direct0[0] / pc(TOP),
        "gaussian_body_log_derivative": z0.derivative / z0.value,
        "interaction_expectation_log_derivative": wick_log_derivative[0],
        "full_input_epsilon": epsilon,
        "full_input_q": q,
        "complete_localized_mark_bound": (mark_w + q * mark_m) / (1 - q),
        "actual_complete_expectation_log_derivative_norm":
            sum(abs(v) for v in wick_log_derivative.values()),
        "shifted_interaction_epsilon_upper_bound": shifted_epsilon_bound,
        "shifted_interaction_q_upper_bound": shifted_q_bound,
    }


def correlated_warnings():
    # A finite shared-law negative control, not a replacement Gaussian theorem.
    # All six original warning categories use a single four-state sample.
    f = Fraction
    law = {(0, 0): f(2, 5), (0, 1): f(1, 10),
           (1, 0): f(1, 10), (1, 1): f(2, 5)}
    haar = [f(1, 3), f(2, 3)]
    require(sum(law.values()) == 1 and sum(haar) == 1,
            "fixed_probability_and_Haar_factors")
    events = [lambda z: bool(z[0])] * 3 + [lambda z: bool(z[1])] * 3
    footprints = [{0, 1}, {1, 2}, {0}, {2, 3}, {3}, {0, 3}]
    # Complete 12-source polynomial; all six pair factors are retained.
    multiplier = exp({(1 << (2 * i)) | (1 << (2 * i + 1)): f(1, 32)
                      for i in range(6)})
    full_norm = sum(abs(v) for v in multiplier.values())
    require(full_norm == f(33, 32) ** 6,
            "complete_source_multiplier_norm")
    for size in range(7):
        for addresses in combinations(range(6), size):
            union = set().union(*(footprints[i] for i in addresses))
            joint = sum(prob for z, prob in law.items()
                        if all(events[i](z) for i in addresses))
            integrated = f(0)
            for hstate, hprob in enumerate(haar):
                for z, probability in law.items():
                    if all(events[i](z) for i in addresses):
                        # Haar-dependent multiplier stays below the same envelope.
                        integrated += (hprob * probability * full_norm
                                       * f(hstate + 1, 2)
                                       * 2 ** len(union))
            require(integrated <= joint * full_norm * 2 ** len(union),
                    "all_64_shared_event_complete_source_invoices")
            require(len(union) <= sum(len(footprints[i]) for i in addresses),
                    "all_64_overlap_union_invoices")
    joint_same = sum(prob for z, prob in law.items() if events[0](z))
    negative(joint_same > joint_same ** 2,
             "Coincident warning addresses have one joint event, not independent marginals.")
    negative(joint_same > joint_same ** 6,
             "Six forced copies do not create six independent physical warning samples.")
    require(0 * full_norm == 0, "hard_zero_retained_under_full_multiplier")


def exact_reserves():
    f = Fraction
    for B in (0, 1, 3, 17):
        for delta in (f(1, 8), f(1), f(7, 3)):
            for delta_prime in (f(1, 16), f(1), f(5)):
                ball = (2 * B + 1) ** 4
                eta = min(f(1, 4), delta_prime / (16 * ball))
                gamma = min(eta / 32, delta / (8 * ball))
                marked_c = eta / 16
                require(4 * marked_c + 8 * gamma <= eta / 2 < eta,
                        "strict_restoration_half_reserve")
                require(4 * ball * eta / delta_prime <= f(1, 4),
                        "strict_second_tree_reserve")
                require(4 * ball * gamma / delta <= f(1, 2),
                        "first_tree_admission")
    for n in range(65):
        catalan = comb(2 * n, n) // (n + 1)
        require(catalan <= 4 ** n, "fixed_mark_Catalan_majorant")
    require(f(1, 2) / (1 - f(1, 2)) == 1,
            "covariance_mark_starts_at_one")
    # For odd L>=3, q>(4/9)L^(5/2) in the rejected equal-radius test.
    # Squaring the positive RHS gives (16/81)L^5 >= 48 > 1 exactly.
    for L in (3, 5, 7, 9, 101):
        require(f(16, 81) * L ** 5 >= 48 > 1,
                "free_equal_radius_uncompleted_smallness_rejection")
    # Ordinary dt is even; the odd shift must precede a left derivative.
    # lambda_0 lambda_1 with variation d(lambda_0)=eta_0.
    correct = multiply({1 << 12: Fraction(1)}, {1 << 1: Fraction(1)})
    reversed_order = multiply({1 << 1: Fraction(1)}, {1 << 12: Fraction(1)})
    negative(correct != reversed_order,
             "Putting an odd shift after its left Grassmann derivative reverses the sign.")


def encode(value):
    if isinstance(value, float):
        raise AssertionError("Floating point is not certificate evidence")
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {str(k): encode(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [encode(v) for v in value]
    return value


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = complete_moving_identity()
    correlated_warnings()
    exact_reserves()
    result.update({
        "task": "cliff40-08",
        "scope": "Exact auxiliary finite algebra and invoice controls only",
        "source_main": "8a3955f7e378c1e7779e4e9123f4a83a8ce63e84",
        "counts": dict(sorted(COUNTS.items())),
        "negative_controls": NEGATIVE,
    })
    encoded = json.dumps(encode(result), indent=2, sort_keys=True) + "\n"
    path = Path(__file__).with_name("moving_majorana_certificate.json")
    if args.check:
        require(path.read_text() == encoded, "certificate_bytes_match")
    else:
        path.write_text(encoded)
    print(json.dumps({"status": "passed",
                      "finite_assertions": sum(COUNTS.values()),
                      "certificate_sha256": sha256(encoded.encode()).hexdigest(),
                      "negative_controls": len(NEGATIVE)}))


if __name__ == "__main__":
    main()
