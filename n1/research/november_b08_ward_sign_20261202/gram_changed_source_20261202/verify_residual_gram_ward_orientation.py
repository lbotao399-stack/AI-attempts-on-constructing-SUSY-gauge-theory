#!/usr/bin/env python3
"""Exact complete finite-transfer replay; Python standard library only.

This is an algebraic information-limit example, not a Wilson gauge integral.
All four two-mode occupation states, four spinor outputs, both arcs and both
independent history sums are retained. No random sampling or floating point.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


COUNTS: dict[str, int] = {}
HISTORY_PAIRS = 0


def check(condition, group):
    if not condition:
        raise AssertionError(group)
    COUNTS[group] = COUNTS.get(group, 0) + 1


def zeros(n, m=None):
    return [[F(0) for _ in range(n if m is None else m)] for _ in range(n)]


def diagonal(xs):
    out = zeros(len(xs))
    for i, value in enumerate(xs):
        out[i][i] = F(value)
    return out


def transpose(a):
    return [list(x) for x in zip(*a)]


def add(a, b):
    return [[x + y for x, y in zip(row, other)] for row, other in zip(a, b)]


def scale(x, a):
    return [[x * y for y in row] for row in a]


def subtract(a, b):
    return add(a, scale(-1, b))


def multiply(a, b):
    bt = transpose(b)
    return [[sum((x * y for x, y in zip(row, col)), F(0))
             for col in bt] for row in a]


def apply(a, v):
    return [sum((x * y for x, y in zip(row, v)), F(0)) for row in a]


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def determinant2(a):
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def positive_semidefinite(a):
    """Exact symmetric elimination, including null pivots."""
    if a != transpose(a):
        return False
    a = [row[:] for row in a]
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(a[k][j] != 0 for j in range(k + 1, len(a))):
                return False
            continue
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                a[i][j] -= a[i][k] * a[k][j] / pivot
                a[j][i] = a[i][j]
    return True


def power_two(n):
    return F(2 ** n) if n >= 0 else F(1, 2 ** (-n))


GAMMA0 = [[F(x) for x in row] for row in
          [[0, 0, 1, 0], [0, 0, 0, 1],
           [1, 0, 0, 0], [0, 1, 0, 0]]]
COHERENT = [[F(x) for x in row] for row in
            [[0, 0, 0, 1], [0, 0, -1, 0],
             [0, -1, 0, 0], [1, 0, 0, 0]]]
CHARGE = scale(-1, multiply(COHERENT, GAMMA0))
IDENTITY = diagonal([1, 1, 1, 1])
TRANSFER = diagonal([1, F(1, 2), F(1, 2), 1])
INVERSE = diagonal([1, 2, 2, 1])
PARITY = diagonal([1, -1, -1, 1])
MINUS = [F(1, 2), F(1, 2), F(-1, 2), F(-1, 2)]
PLUS = [F(1, 2)] * 4
OTHER_MINUS = apply(COHERENT, PLUS)


def spin_left(a, marks):
    out = [zeros(4) for _ in range(4)]
    for i in range(4):
        for j in range(4):
            out[i] = add(out[i], scale(a[i][j], marks[j]))
    return out


def source_add(a, b, coefficient=F(1)):
    return [add(x, scale(coefficient, y)) for x, y in zip(a, b)]


def source_scale(coefficient, a):
    return [scale(coefficient, x) for x in a]


def derivative(a):
    return [scale(F(1, 2), subtract(multiply(multiply(TRANSFER, x), INVERSE),
                                   multiply(multiply(INVERSE, x), TRANSFER)))
            for x in a]


def add_complete_pair(marks, even, odd, spinor):
    reflected = apply(COHERENT, spinor)
    for a in range(4):
        marks[a][even][odd] += spinor[a]
        marks[a][odd][even] += reflected[a]


def make_sources(n, beta, electric_scale, extra):
    coefficient = 2 * F(n) / (F(n) + beta)
    electric = [zeros(4) for _ in range(4)]
    magnetic = [zeros(4) for _ in range(4)]
    add_complete_pair(electric, 0, 1, [electric_scale * x for x in MINUS])
    add_complete_pair(magnetic, 0, 1,
                      [-coefficient * electric_scale * x for x in MINUS])
    add_complete_pair(magnetic, 3, 2, PLUS)
    if extra:
        add_complete_pair(magnetic, 3, 1, [extra * x for x in OTHER_MINUS])
    return coefficient, electric, magnetic


def trace_terms(a, b, n, t):
    """Every ordered pair of all four transfer states; four outputs summed."""
    eigenvalues = [F(1), F(1, 2), F(1, 2), F(1)]
    vacuum = 2 * (1 + power_two(-n))
    return [eigenvalues[s] ** (n - t - 2) * eigenvalues[r] ** (t - 2)
            * sum((a[k][r][s] * b[k][r][s] for k in range(4)), F(0))
            / (n ** 3 * vacuum)
            for r in range(4) for s in range(4)]


def inner(a, b, n, t):
    return sum(trace_terms(a, b, n, t), F(0))


def gram(columns, n, t):
    return [[inner(a, b, n, t) for b in columns] for a in columns]


def short_inner(a, b, inverse_side=None):
    out = F(0)
    for left, right in zip(a, b):
        if inverse_side == "left":
            right = multiply(INVERSE, right)
        elif inverse_side == "right":
            right = multiply(right, INVERSE)
        out += sum((left[i][j] * right[i][j]
                    for i in range(4) for j in range(4)), F(0))
    return out


def short_gram(columns, inverse_side=None):
    return [[short_inner(a, b, inverse_side) for b in columns] for a in columns]


def original_readers(current, field, n, t):
    return [inner(current, spin_left(GAMMA0, field), n, t),
            inner(current, field, n, t)]


def audit_frame():
    check(multiply(GAMMA0, GAMMA0) == IDENTITY, "original Clifford frame")
    check(multiply(COHERENT, COHERENT) == IDENTITY, "original Clifford frame")
    check(transpose(CHARGE) == scale(-1, CHARGE), "original Clifford frame")
    check(scale(-1, multiply(CHARGE, GAMMA0)) == COHERENT, "original Clifford frame")
    check(add(multiply(GAMMA0, COHERENT), multiply(COHERENT, GAMMA0)) == zeros(4),
          "original Clifford frame")
    frame = [MINUS, PLUS, apply(COHERENT, MINUS), apply(COHERENT, PLUS)]
    check([[dot(x, y) for y in frame] for x in frame] == IDENTITY,
          "complete four-spinor frame")
    check(apply(GAMMA0, MINUS) == [-x for x in MINUS], "complete four-spinor frame")
    check(apply(GAMMA0, PLUS) == PLUS, "complete four-spinor frame")
    check(all(x != 0 for row in frame for x in row), "complete four-spinor frame")


def audit_fixture(n, beta, electric_scale, extra):
    global HISTORY_PAIRS
    t = n // 3
    coefficient, electric, magnetic = make_sources(n, beta, electric_scale, extra)
    current = source_add(electric, magnetic)
    gamma_electric = spin_left(GAMMA0, electric)
    gamma_magnetic = spin_left(GAMMA0, magnetic)
    gamma_current = spin_left(GAMMA0, current)
    residual_electric = source_add(derivative(electric), gamma_electric, F(3, 4))
    residual_magnetic = source_add(derivative(magnetic), gamma_magnetic, F(-3, 4))
    check(residual_electric == [zeros(4) for _ in range(4)], "exact heavy residual")
    for marks in [electric, magnetic]:
        reflected = spin_left(COHERENT, marks)
        gamma = spin_left(GAMMA0, marks)
        for a in range(4):
            check(transpose(marks[a]) == reflected[a], "complete coherent adjoint")
            check(add(multiply(PARITY, marks[a]), multiply(marks[a], PARITY)) == zeros(4),
                  "complete odd Fock marks")
            check(any(x != 0 for row in marks[a] for x in row), "all spinor outputs")
            # Spatial inversion diag(1,i,-i,1), squared equals fermion parity.
            phases = [0, 1, 3, 0]
            real = zeros(4)
            imag = zeros(4)
            for i in range(4):
                for j in range(4):
                    phase = (phases[i] - phases[j]) % 4
                    if phase in [0, 2]:
                        real[i][j] = (1 if phase == 0 else -1) * marks[a][i][j]
                    else:
                        imag[i][j] = (1 if phase == 1 else -1) * marks[a][i][j]
            check(real == zeros(4) and imag == gamma[a], "complete spatial inversion")
    for residual in [residual_electric, residual_magnetic]:
        reflected = spin_left(COHERENT, residual)
        for a in range(4):
            check(transpose(residual[a]) == scale(-1, reflected[a]),
                  "derivative coherent sign")

    # The original S0 and T0 are represented before either original reader.
    temporal_electric = gamma_electric
    temporal_supercurrent = spin_left(GAMMA0, source_add(magnetic, electric, -1))
    c1, c2 = original_readers(current, current, n, t)
    tau1, tau2 = original_readers(current, derivative(temporal_electric), n, t)
    s1, s2 = original_readers(current, derivative(temporal_supercurrent), n, t)
    dc1 = (original_readers(current, current, n, t + 1)[0]
           - original_readers(current, current, n, t - 1)[0]) / 2
    dc2 = (original_readers(current, current, n, t + 1)[1]
           - original_readers(current, current, n, t - 1)[1]) / 2
    check([s1 + 2 * tau1, s2 + 2 * tau2] == [dc2, dc1], "original Ward current identity")
    check(dc2 == inner(current, derivative(current), n, t), "actual stencil orientation")
    check(dc1 == inner(current, spin_left(GAMMA0, derivative(current)), n, t),
          "actual stencil orientation")
    vacuum = 2 * (1 + power_two(-n))
    w = (power_two(-(t - 2)) + power_two(-(n - t - 2))) / (n ** 3 * vacuum)
    folded = (power_two(t) - 1) / (power_two(t) + 1)
    square = (1 - coefficient) ** 2 * electric_scale ** 2 + extra ** 2
    expected = [w * folded * (square - 1), w * (1 + square),
                -F(3, 4) * w * folded * (1 - coefficient) * electric_scale ** 2,
                -F(3, 4) * w * (1 - coefficient) * electric_scale ** 2,
                F(3, 4) * w * (1 - square), -F(3, 4) * w * folded * (1 + square)]
    check([c1, c2, tau1, tau2, dc1, dc2] == expected, "unfolded equals folded exact rows")
    numerator = s2 * tau1 - s1 * tau2
    denominator = c1 * tau2 - c2 * tau1
    wronskian = c1 * dc1 - c2 * dc2
    check(numerator == F(9, 8) * w ** 2 * folded * (coefficient - 1) * electric_scale ** 2,
          "exact numerator orientation")
    check(denominator == F(3, 2) * w ** 2 * folded * (1 - coefficient) * electric_scale ** 2,
          "exact original denominator")
    check(wronskian == 3 * w ** 2 * folded * square, "exact current Wronskian")
    check((c2 + c1) / 2 > 0 and (c2 - c1) / 2 > 0, "both reflected norms positive")
    if extra:
        check(wronskian > 0, "strict Wronskian through crossing")
    if beta != n:
        check(numerator / denominator == F(-3, 4), "unchanged Ward quotient")
    if beta < n:
        check(numerator > 0, "positive numerator below threshold")
    elif beta > n:
        check(numerator < 0, "negative numerator above threshold")
    else:
        check(numerator == denominator == 0, "retained common zero")

    tau1_terms = trace_terms(current, derivative(electric), n, t)
    tau2_terms = trace_terms(current, spin_left(GAMMA0, derivative(electric)), n, t)
    s1_terms = trace_terms(current, derivative(source_add(magnetic, electric, -1)), n, t)
    s2_terms = trace_terms(current, spin_left(GAMMA0, derivative(source_add(magnetic, electric, -1))), n, t)
    joined = sum((tau1_terms[i] * s2_terms[j] - tau2_terms[i] * s1_terms[j]
                  for i in range(16) for j in range(16)), F(0))
    HISTORY_PAIRS += 16 * 16
    check(joined == numerator, "two complete independent histories")

    columns = [electric, magnetic]
    residuals = [residual_electric, residual_magnetic]
    g2, r2 = gram(columns, n, t), gram(residuals, n, t)
    radius2 = F(9, 4) * (coefficient ** 2 * electric_scale ** 2 + extra ** 2) / (1 + extra ** 2)
    check(positive_semidefinite(subtract(scale(radius2, g2), r2)), "all-complex two-source Gram inequality")
    check(dot([coefficient, 1], apply(subtract(scale(radius2, g2), r2), [coefficient, 1])) == 0,
          "sharp two-source Gram constant")
    columns += [gamma_electric, gamma_magnetic]
    residuals += [spin_left(GAMMA0, residual_electric), spin_left(GAMMA0, residual_magnetic)]
    g4, r4 = gram(columns, n, t), gram(residuals, n, t)
    radius4 = F(9, 4) * (coefficient ** 2 * electric_scale ** 2 + extra ** 2) / (power_two(-t) + extra ** 2)
    check(positive_semidefinite(subtract(scale(radius4, g4), r4)), "all-complex four-reader Gram inequality")
    equality = [coefficient, 1, coefficient, 1]
    check(dot(equality, apply(subtract(scale(radius4, g4), r4), equality)) == 0,
          "sharp four-reader Gram constant")
    if not extra and electric_scale == F(1, n):
        check(radius2 == F(9) / (n + beta) ** 2, "exact beta residual scale")
        check(radius4 == radius2 * power_two(t), "exact both-arc reader amplification")
    if electric_scale == power_two(-n) and extra == electric_scale:
        check(radius4 <= F(45, 4) * power_two(-5 * t), "bounded-mark four-reader residual")
    short = short_gram(columns)
    check(positive_semidefinite(subtract(short, scale(electric_scale ** 2 / 4, IDENTITY))),
          "complete short Gram floor")
    check(positive_semidefinite(subtract(scale(14, IDENTITY), short)), "bounded complete marks")
    for side in ["left", "right"]:
        check(positive_semidefinite(subtract(scale(2, short), short_gram(columns, side))),
              "both exact inverse forms")
    floor = power_two(-8 * t) / (4 * n ** 3)
    check(positive_semidefinite(subtract(g4, scale(floor, IDENTITY))), "physical-unit four-Gram floor")

    # Exact Gram readout criterion: both readers remain complete original fields.
    readers = [current, gamma_current]
    response = [[inner(a, derivative(b), n, t) for b in [electric, magnetic]] for a in readers]
    leading = [[-F(3, 4) * inner(a, gamma_electric, n, t),
                F(3, 4) * inner(a, gamma_magnetic, n, t)] for a in readers]
    error = [[inner(a, b, n, t) for b in [residual_electric, residual_magnetic]] for a in readers]
    check(response == add(leading, error), "exact same-Gram response decomposition")
    check(determinant2(response) == numerator, "original determinant equals response determinant")
    reader_gram = gram(readers, n, t)
    # Exact block-matrix form of the sharp Cauchy operator estimate.
    block = [scale(radius2, g2)[i] + transpose(error)[i] for i in range(2)]
    block += [error[i] + reader_gram[i] for i in range(2)]
    check(positive_semidefinite(block), "exact Gram-normalized readout error")
    if not extra:
        check(determinant2(leading) == numerator, "orientation survives zero determinant error")

    # Coauthor /root's exact reader-weighted full-heavy-residual criterion.
    derivative_current = derivative(current)
    residual_current = source_add(residual_electric, residual_magnetic)
    gplus = -dc2

    def reader_weight(mark):
        return source_add(source_scale(gplus, mark), spin_left(GAMMA0, mark), dc1)

    weighted_derivative = inner(derivative_current, reader_weight(derivative_current), n, t)
    weighted_residual = inner(residual_current, reader_weight(residual_current), n, t)
    weighted_cross = inner(derivative_current, reader_weight(residual_current), n, t)
    check(F(3, 2) * numerator == -weighted_derivative + weighted_cross,
          "exact full-heavy-residual Ward identity")
    check(inner(current, reader_weight(current), n, t) == wronskian,
          "exact reader-weighted current norm")
    slope_gap = gplus ** 2 - dc1 ** 2
    check(inner(current, reader_weight(derivative_current), n, t) == -slope_gap,
          "exact reader-weighted centered pairing")
    neighboring = (inner(current, current, n, t + 2)
                   + inner(current, current, n, t - 2)
                   - 2 * inner(current, current, n, t)) / 4
    check(inner(derivative_current, derivative_current, n, t) == neighboring,
          "complete neighboring-time derivative domain")
    if gplus > abs(dc1):
        check(weighted_derivative >= 0 and weighted_residual >= 0,
              "strictly positive original reader weight")
        check(slope_gap ** 2 <= wronskian * weighted_derivative,
              "exact current-weighted Cauchy margin")
        check(weighted_cross ** 2 <= weighted_derivative * weighted_residual,
              "exact residual-weighted Cauchy margin")
        if weighted_residual < weighted_derivative:
            check(numerator < 0, "sharp weighted-norm sign criterion")
        if numerator > 0:
            check(weighted_residual >= weighted_derivative,
                  "counterexample fails necessary weighted threshold")
        for epsilon in [F(1, 64), F(1, 32), F(1, 16), F(1, 8), F(1, 4), F(1, 2)]:
            if weighted_residual <= epsilon ** 2 * wronskian and epsilon * wronskian < slope_gap:
                bound = -F(2, 3) * slope_gap * (slope_gap - epsilon * wronskian) / wronskian
                check(numerator <= bound < 0, "explicit original-reader signed margin")
                break


def audit_all_period_arguments():
    # Finite rational certificate for exp(4)>36; log(36)<4 is then strict.
    term, lower = F(1), F(1)
    for k in range(1, 9):
        term *= F(4, k)
        lower += term
    check(lower > 36, "all-period logarithmic ray proof")
    check(36 - 4 * 4 > 0, "all-period logarithmic ray proof")
    check(3 - F(12, 36) > 0, "all-period logarithmic ray proof")
    # log(1+3/N)<=3/N propagates N-4logN>0 by steps of three.
    check(F(8, 3) + 3 + F(2, 36) < 8, "all-period explicit Gram floor comparison")
    check(8 * 36 < 2640 * 36 ** 4, "all-period explicit Gram floor comparison")
    check(F(45, 4) * power_two(-60) < F(1, 16), "small full four-reader residual at N=36")


def audit_sources(cache, manifest_path):
    manifest = json.loads(manifest_path.read_text())
    verified = []
    for entry in manifest["sources"]:
        path = cache / entry["commit"] / entry["path"]
        data = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        sha256 = hashlib.sha256(data).hexdigest()
        check(blob == entry["git_blob_sha1"], "immutable source Git blob")
        check(sha256 == entry["sha256"], "immutable source SHA-256")
        verified.append({"path": entry["path"], "git_blob_sha1": blob, "sha256": sha256})
    return verified


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    audit_frame()
    audit_all_period_arguments()
    fixtures = []
    for n in [36, 39, 48, 96]:
        for beta in [F(1), F(n, 2), F(n), F(2 * n), F(n ** 2)]:
            for version in ["two_source", "small_four_reader", "strict_wronskian"]:
                electric_scale = F(1, n) if version == "two_source" else power_two(-n)
                extra = electric_scale if version == "strict_wronskian" else F(0)
                audit_fixture(n, beta, electric_scale, extra)
                fixtures.append({"N": n, "beta": str(beta), "version": version})
    check(COUNTS.get("explicit original-reader signed margin", 0) > 0,
          "nonvacuous reader-margin verification")
    source_rows = audit_sources(args.source_cache, Path(__file__).with_name("residual_gram_ward_sources.json"))
    result = {"status": "PASS", "exact_assertions": sum(COUNTS.values()),
              "groups": COUNTS, "fixtures": fixtures,
              "complete_independent_history_pairs": HISTORY_PAIRS,
              "complete_fock_states_per_fixture": 4,
              "complete_spinor_outputs_per_fixture": 4,
              "source_blobs": source_rows,
              "scope": "Exact finite positive-transfer algebra; no Wilson integral, numerical approximation, score, or all-period inference from fixtures."}
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
