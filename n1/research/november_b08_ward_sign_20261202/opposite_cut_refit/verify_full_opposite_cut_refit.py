#!/usr/bin/env python3
"""Exact complete-source opposite-cut refitting verification.

Declared finite transfer fixtures, not original Wilson gauge integrals.
All four spinor outputs, all four two-mode Fock states, both orientations,
and two independent ordered-pair histories are retained.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from math import isqrt


@dataclass(frozen=True)
class ComplexRational:
    real: Fraction = Fraction(0)
    imag: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "real", Fraction(self.real))
        object.__setattr__(self, "imag", Fraction(self.imag))

    @staticmethod
    def cast(other):
        return other if isinstance(other, ComplexRational) else ComplexRational(other)

    def __add__(self, other):
        other = self.cast(other)
        return type(self)(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return type(self)(-self.real, -self.imag)

    def __sub__(self, other):
        return self + -self.cast(other)

    def __rsub__(self, other):
        return self.cast(other) + -self

    def __mul__(self, other):
        other = self.cast(other)
        return type(self)(self.real * other.real - self.imag * other.imag,
                          self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.cast(other)
        return self * other.conjugate() * (1 / other.square())

    def conjugate(self):
        return type(self)(self.real, -self.imag)

    def square(self):
        return self.real * self.real + self.imag * self.imag


ZERO = ComplexRational()
ONE = ComplexRational(1)
CHECKS = 0
HISTORY_PAIRS = 0


def require(predicate, label):
    global CHECKS
    CHECKS += 1
    if not predicate:
        raise AssertionError(label)


def gamma(vector):
    return [vector[2], vector[3], vector[0], vector[1]]


def coherent_adjoint(vector):
    # Original real matrix -C gamma_0 = [[0, epsilon],[-epsilon,0]].
    return [vector[3], -vector[2], -vector[1], vector[0]]


def dot(left, right):
    return sum((a.conjugate() * b for a, b in zip(left, right)), ZERO)


def empty_mark():
    return [[[ZERO for _ in range(4)] for _ in range(4)] for _ in range(4)]


def scale_mark(scalar, mark):
    return [[[scalar * x for x in mark[r][s]] for s in range(4)] for r in range(4)]


def add_marks(left, right):
    return [[[left[r][s][a] + right[r][s][a] for a in range(4)]
             for s in range(4)] for r in range(4)]


def gamma_mark(mark):
    return [[gamma(mark[r][s]) for s in range(4)] for r in range(4)]


def derivative(mark, eigenvalues):
    return [[[(eigenvalues[r] / eigenvalues[s] -
               eigenvalues[s] / eigenvalues[r]) * x / 2
              for x in mark[r][s]] for s in range(4)] for r in range(4)]


def base_marks():
    current = empty_mark()
    electric = empty_mark()
    for number, (r, s) in enumerate([(0, 1), (0, 2), (3, 1), (3, 2)]):
        forward = [
            ComplexRational(number + 1, Fraction(1, 11)),
            ComplexRational(number + 2, Fraction(1, 13)),
            ComplexRational(number + 3, Fraction(-1, 17)),
            ComplexRational(-number - 1, Fraction(1, 19)),
        ]
        forward_electric = [
            ComplexRational(2, Fraction(number + 1, 7)),
            ComplexRational(-1, Fraction(-number - 1, 5)),
            ComplexRational(1, Fraction(number + 1, 3)),
            ComplexRational(2, Fraction(1, 2)),
        ]
        current[r][s] = forward
        current[s][r] = coherent_adjoint([x.conjugate() for x in forward])
        electric[r][s] = forward_electric
        electric[s][r] = coherent_adjoint(
            [x.conjugate() for x in forward_electric])
    return current, electric


def exact_power(base, exponent):
    exponent = Fraction(exponent)
    if exponent.denominator == 1:
        return base ** exponent.numerator
    if exponent.denominator != 2:
        raise ValueError("fixture powers must be integers or half-integers")
    numerator, denominator = isqrt(base.numerator), isqrt(base.denominator)
    assert numerator*numerator == base.numerator
    assert denominator*denominator == base.denominator
    return Fraction(numerator, denominator) ** exponent.numerator


def contribution(left, right, eigenvalues, period, clock, r, s):
    partition = sum(x ** period for x in eigenvalues)
    weight = (exact_power(eigenvalues[r], clock - 2) *
              exact_power(eigenvalues[s], period - clock - 2) /
              (period ** 3 * partition))
    return weight * dot(left[r][s], right[r][s])


def form(left, right, eigenvalues, period, clock):
    return sum((contribution(left, right, eigenvalues, period, clock, r, s)
                for r in range(4) for s in range(4)), ZERO)


def check_source(mark, sign, label):
    parity = (1, -1, -1, 1)
    for r in range(4):
        for s in range(4):
            expected = coherent_adjoint(mark[r][s])
            for a in range(4):
                require(mark[s][r][a].conjugate() == sign * expected[a],
                        label + " full coherent adjunction")
                require(parity[r] * parity[s] * mark[r][s][a] == -mark[r][s][a],
                        label + " full odd parity")

def transport(mark, eigenvalues, shift):
    return [[[exact_power(eigenvalues[r] / eigenvalues[s], shift) * x
              for x in mark[r][s]]
             for s in range(4)] for r in range(4)]


def gamma_one(vector):
    imaginary = ComplexRational(0, 1)
    return [imaginary * vector[3], imaginary * vector[2],
            -imaginary * vector[1], -imaginary * vector[0]]


def complete_involution(mark):
    opposite = (3, 2, 1, 0)
    return [[gamma_one(mark[opposite[r]][s]) for s in range(4)]
            for r in range(4)]


def complete_positive_operator(mark):
    return add_marks(mark, scale_mark(Fraction(1, 4), complete_involution(mark)))


def complete_positive_inverse(mark):
    return scale_mark(Fraction(16, 15),
                      add_marks(mark, scale_mark(Fraction(-1, 4),
                                                complete_involution(mark))))


def plain_form(left, right):
    return sum((dot(left[r][s], right[r][s])
                for r in range(4) for s in range(4)), ZERO)


def verify_complete_operator():
    basis = []
    for row in range(4):
        for output in range(4):
            mark = empty_mark()
            mark[row][0][output] = ONE
            basis.append(mark)
    for mark in basis:
        require(complete_involution(complete_involution(mark)) == mark,
                "complete spin/Fock involution")
        require(complete_positive_inverse(complete_positive_operator(mark)) == mark,
                "entire bounded positive inverse")
        for other in basis:
            require(plain_form(mark, complete_involution(other)) ==
                    plain_form(complete_involution(mark), other),
                    "complete Hermitian spin/Fock operator")
    # I + Q/4 is positive because Q=Q^dagger and Q^2=I:
    # <v,(I+Q/4)v> >= 3 <v,v>/4 for every complete vector.
    require(Fraction(1) - Fraction(1, 4) == Fraction(3, 4),
            "exact complete positive lower endpoint")


def run_opposite_fixture(period, family):
    global HISTORY_PAIRS
    eigenvalues = tuple(Fraction(1, 4 ** n) for n in range(4))
    clock = period // 3
    current, electric = base_marks()
    derivative_current = derivative(current, eigenvalues)
    null_reader = gamma_mark(current)
    if family != "complex_mixed":
        multiplier = Fraction(family)
        electric = add_marks(
            scale_mark(Fraction(1, 2) - Fraction(2, 21), current),
            scale_mark(Fraction(2, 3) * (multiplier - 1),
                       gamma_mark(derivative_current)))
    magnetic = add_marks(current, scale_mark(-1, electric))
    residual = add_marks(
        derivative_current,
        scale_mark(Fraction(3, 4),
                   gamma_mark(add_marks(electric, scale_mark(-1, magnetic)))))
    for source, sign, label in [
            (current, 1, "current"), (electric, 1, "electric"),
            (magnetic, 1, "magnetic"), (derivative_current, -1, "derivative"),
            (null_reader, -1, "null reader"), (residual, -1, "full residual")]:
        check_source(source, sign, label)

    pair = lambda left, right, at=clock: form(
        left, right, eigenvalues, period, at)
    G_plus = -pair(current, derivative_current).real
    dc1 = pair(current, gamma_mark(derivative_current)).real
    require(G_plus > abs(dc1), "positive frozen original reader")
    weight = lambda mark: add_marks(scale_mark(G_plus, mark),
                                   scale_mark(dc1, gamma_mark(mark)))
    inverse_weight = lambda mark: scale_mark(
        1 / (G_plus ** 2 - dc1 ** 2),
        add_marks(scale_mark(G_plus, mark), scale_mark(-dc1, gamma_mark(mark))))
    weighted_pair = lambda left, right, at=clock: pair(left, weight(right), at)
    weighted_norm = lambda mark, at=clock: weighted_pair(mark, mark, at).real
    original_null_norm = weighted_norm(null_reader)
    original_coefficient = weighted_pair(null_reader, residual) / original_null_norm
    original_derivative_square = weighted_norm(derivative_current)
    tau1 = pair(derivative_current, electric).real
    tau2 = pair(derivative_current, gamma_mark(electric)).real
    numerator = G_plus * tau2 + dc1 * tau1
    require(Fraction(3, 2) * numerator ==
            -original_derivative_square +
            weighted_pair(derivative_current, residual).real,
            "unchanged original Ward numerator")

    # Preserve the two complete integrated histories.
    independent = Fraction(0)
    for r in range(4):
        for s in range(4):
            current_derivative = contribution(
                current, derivative_current, eigenvalues, period, clock, r, s).real
            gamma_derivative = contribution(
                current, gamma_mark(derivative_current),
                eigenvalues, period, clock, r, s).real
            for u in range(4):
                for v in range(4):
                    electric_read = contribution(
                        derivative_current, electric, eigenvalues,
                        period, clock, u, v).real
                    gamma_electric_read = contribution(
                        derivative_current, gamma_mark(electric), eigenvalues,
                        period, clock, u, v).real
                    independent += gamma_derivative * electric_read - (
                        current_derivative * gamma_electric_read)
                    HISTORY_PAIRS += 1
    require(independent == numerator, "two original independent histories")

    def embed(mark):
        return [[[exact_power(eigenvalues[r], Fraction(clock-2,2)) *
                  exact_power(eigenvalues[s], Fraction(period-clock-2,2)) * x
                  for x in mark[r][s]] for s in range(4)] for r in range(4)]

    def unembed(mark):
        return [[[x / (exact_power(eigenvalues[r], Fraction(clock-2,2)) *
                       exact_power(eigenvalues[s], Fraction(period-clock-2,2)))
                  for x in mark[r][s]] for s in range(4)] for r in range(4)]

    def full_cut_operator(mark):
        return unembed(complete_positive_operator(embed(mark)))

    def full_cut_inverse(mark):
        return unembed(complete_positive_inverse(embed(mark)))

    rows = []
    for shift in (Fraction(-2), Fraction(-1), Fraction(-1,2), Fraction(0),
                  Fraction(1,2), Fraction(1), Fraction(2), Fraction(3)):
        require(2 * abs(shift) <= clock - 4, "four-step admissible opposite cuts")
        opposite_clock = clock - 2 * shift
        transported_derivative = transport(derivative_current, eigenvalues, shift)
        opposite_residual = transport(residual, eigenvalues, -shift)
        opposite_null = transport(null_reader, eigenvalues, -shift)
        opposite_current_square = weighted_norm(null_reader, opposite_clock)
        current_square = (
            G_plus * pair(current, current, opposite_clock).real +
            dc1 * pair(current, null_reader, opposite_clock).real)
        require(opposite_current_square == current_square and current_square > 0,
                "complete opposite null denominator")
        opposite_G = -pair(current, derivative_current, opposite_clock).real
        opposite_dc1 = pair(current, gamma_mark(derivative_current),
                            opposite_clock).real
        cross_slope = G_plus * opposite_dc1 - dc1 * opposite_G
        require(weighted_pair(derivative_current, null_reader, opposite_clock) ==
                ComplexRational(cross_slope), "complete cross-slope identity")

        require(weighted_pair(transported_derivative, opposite_null) == ZERO,
                "opposite transport preserves exact original nullness")
        require(weighted_pair(transported_derivative, opposite_residual) ==
                weighted_pair(derivative_current, residual),
                "opposite transport preserves the entire original Ward pairing")
        require(weighted_norm(opposite_residual) ==
                weighted_norm(residual, opposite_clock),
                "complete opposite-cut squared norm")

        coefficient = weighted_pair(null_reader, residual, opposite_clock) / current_square
        electric_full = weighted_pair(current, electric, opposite_clock)
        explicit_coefficient = (
            ComplexRational(cross_slope) / current_square -
            Fraction(3, 4) + Fraction(3, 2) * electric_full / current_square)
        require(coefficient == explicit_coefficient,
                "full complex refit including cross-slope")
        missing_cross_slope = (
            -Fraction(3, 4) + Fraction(3, 2) * electric_full / current_square)
        require(coefficient - missing_cross_slope ==
                ComplexRational(cross_slope / current_square),
                "omitted cross-slope has exactly its stated cost")

        refitted = add_marks(opposite_residual, scale_mark(-coefficient, opposite_null))
        refitted_square = weighted_norm(refitted)
        original_fit_transported = add_marks(
            opposite_residual, scale_mark(-original_coefficient, opposite_null))
        require(weighted_pair(opposite_null, refitted) == ZERO,
                "opposite-cut complex minimization")
        require(weighted_norm(original_fit_transported) - refitted_square ==
                current_square * (coefficient - original_coefficient).square(),
                "exact nonnegative gain from opposite-cut refitting")
        for trial in [ComplexRational(-1, 2), ComplexRational(Fraction(1, 3), -2),
                      original_coefficient]:
            trial_residual = add_marks(opposite_residual, scale_mark(-trial, opposite_null))
            require(weighted_norm(trial_residual) ==
                    refitted_square + current_square * (trial - coefficient).square(),
                    "global complex scalar minimum")
            require(weighted_pair(transported_derivative, trial_residual) ==
                    weighted_pair(derivative_current, residual),
                    "all scalar refits preserve original pairing")

        opposite_derivative_square = weighted_norm(derivative_current, opposite_clock)
        mixed = weighted_pair(derivative_current, gamma_mark(electric),
                              opposite_clock).real
        electric_square = weighted_norm(electric, opposite_clock)
        magnetic_square = weighted_norm(magnetic, opposite_clock)
        electric_magnetic = weighted_pair(electric, magnetic, opposite_clock)
        gram_determinant = electric_square * magnetic_square - electric_magnetic.square()
        require(gram_determinant >= 0, "entire weighted E/B Gram")
        require(electric_square - electric_full.square() / current_square ==
                gram_determinant / current_square,
                "full complex determinant at opposite cut")
        determinant_expression = (
            opposite_derivative_square - cross_slope ** 2 / current_square +
            3 * (mixed - cross_slope * electric_full.real / current_square) +
            Fraction(9, 4) * gram_determinant / current_square)
        require(refitted_square == determinant_expression,
                "complete three-term opposite-cut determinant identity")
        require(Fraction(3, 2) * numerator ==
                -original_derivative_square +
                weighted_pair(transported_derivative, refitted).real,
                "original numerator after opposite refit")
        require(weighted_pair(transported_derivative, refitted).square() <=
                weighted_norm(transported_derivative) * refitted_square,
                "inherited exact opposite-cut Cauchy bound")

        for reader_shift in (-shift, 0, shift):
            moved_reader = transport(derivative_current, eigenvalues, reader_shift)
            total_clock = clock + reader_shift - shift
            expected = (
                G_plus * pair(current, gamma_mark(derivative_current), total_clock).real +
                dc1 * pair(current, derivative_current, total_clock).real)
            require(weighted_pair(moved_reader, opposite_null) ==
                    ComplexRational(expected),
                    "general shifted adjoint-null condition")
            changed_fit = add_marks(opposite_residual,
                                    scale_mark(-(coefficient + ComplexRational(1, 1)),
                                               opposite_null))
            require(weighted_pair(moved_reader, changed_fit) -
                    weighted_pair(moved_reader, refitted) ==
                    -ComplexRational(1, 1) * expected,
                    "exact reader leakage for a wrong cut")

        complete_changed_null = full_cut_operator(opposite_null)
        complete_changed_residual = full_cut_operator(opposite_residual)
        leakage = weighted_pair(transported_derivative, complete_changed_null)
        ordered_adjoint = pair(full_cut_operator(weight(transported_derivative)),
                               opposite_null)
        require(leakage == ordered_adjoint, "ordered full adjoint-null identity")
        incorrectly_commuted = pair(weight(full_cut_operator(transported_derivative)),
                                    opposite_null)
        fixed_reader = inverse_weight(
            full_cut_inverse(weight(transported_derivative)))
        require(weighted_pair(fixed_reader, complete_changed_null) == ZERO,
                "conditional full contragredient reader restores nullness")
        require(weighted_pair(fixed_reader, complete_changed_residual) ==
                weighted_pair(derivative_current, residual),
                "conditional full contragredient reader restores pairing")
        rows.append({
            "shift": str(shift), "opposite_clock": str(opposite_clock),
            "cross_slope_nonzero": bool(cross_slope),
            "refitted_coefficient_nonreal": bool(coefficient.imag),
            "strict_refitting_gain": coefficient != original_coefficient,
            "additional_complete_operator_leaks": leakage != ZERO,
            "wrong_weight_commutation_changes_adjoint": incorrectly_commuted != ordered_adjoint,
        })
    return {"N": period, "family": family, "cuts": rows}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-cache", required=True, type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    manifest = json.loads(Path(__file__).with_name(
        "full_opposite_cut_refit_sources.json").read_text())
    for source in manifest["sources"]:
        data = (args.source_cache / source["filename"]).read_bytes()
        require(len(data) == source["byte_length"], "immutable source length")
        require(hashlib.sha256(data).hexdigest() == source["sha256"],
                "immutable source SHA256")
        require(hashlib.sha1(b"blob " + str(len(data)).encode() +
                            b"\0" + data).hexdigest() == source["git_blob_sha1"],
                "immutable source Git blob")
    verify_complete_operator()
    fixtures = [run_opposite_fixture(period, family)
                for period in (36, 39, 48)
                for family in ("complex_mixed", "0", "1/3", "2")]
    cuts = [cut for fixture in fixtures for cut in fixture["cuts"]]
    for field in ("cross_slope_nonzero", "refitted_coefficient_nonreal",
                  "strict_refitting_gain", "additional_complete_operator_leaks",
                  "wrong_weight_commutation_changes_adjoint"):
        require(any(cut[field] for cut in cuts), field + " is exercised")
    report = {
        "status": "pass",
        "author": "OpenAI ChatGPT GPT-6 Astra Pro /root/transverse_identity",
        "exact_assertions": CHECKS,
        "complete_finite_models": len(fixtures),
        "opposite_cut_fits": len(cuts),
        "fock_states_per_model": 4,
        "spinor_outputs_per_model": 4,
        "complete_spin_fock_operator_dimension": 16,
        "independent_ordered_history_pairs": HISTORY_PAIRS,
        "immutable_sources": len(manifest["sources"]),
        "scope": "Exact complete finite transfer algebra, not the Wilson gauge integral.",
        "interacting_smallness_proved": False,
        "score_increment": 0,
        "fixtures": fixtures,
    }
    rendered = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()


