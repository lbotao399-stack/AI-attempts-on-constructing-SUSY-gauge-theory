#!/usr/bin/env python3
"""Exact full-current checks for the native inward-cut lower bound."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


CHECKS = 0


def check(statement, label):
    global CHECKS
    CHECKS += 1
    if not statement:
        raise AssertionError(label)


def z(real=0, imag=0):
    return (F(real), F(imag))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1],
            x[0] * y[1] + x[1] * y[0])


def scale(a, x):
    return (a * x[0], a * x[1])


def conj(x):
    return (x[0], -x[1])


def abs2(x):
    return x[0] ** 2 + x[1] ** 2


def pow2(exponent):
    exponent = F(exponent)
    if exponent.denominator != 1:
        raise ValueError("Fixture exponents must have exact rational powers.")
    exponent = exponent.numerator
    return F(2 ** exponent) if exponent >= 0 else F(1, 2 ** (-exponent))


def ch(gap, h):
    return (pow2(2 * gap * h) + pow2(-2 * gap * h)) / 2


def sh(gap, h):
    return (pow2(2 * gap * h) - pow2(-2 * gap * h)) / 2


GAMMA = (1, 1, -1, -1)
J = ((0, 0, 0, 1), (0, 0, -1, 0),
     (0, -1, 0, 0), (1, 0, 0, 0))
PARITY = (1, -1, -1, 1)
EDGES = ((0, 1), (0, 2), (1, 3), (2, 3))


def j_action(vector):
    return tuple(sum_z(scale(J[a][b], vector[b]) for b in range(4))
                 for a in range(4))


def sum_z(values):
    out = z()
    for value in values:
        out = add(out, value)
    return out


def empty_mark():
    return [[[z() for _ in range(4)] for _ in range(4)] for _ in range(4)]


def make_mark(vectors):
    mark = empty_mark()
    for (r, s), vector in vectors.items():
        reverse = j_action(tuple(conj(value) for value in vector))
        for a in range(4):
            mark[a][r][s] = vector[a]
            mark[a][s][r] = reverse[a]
    return mark


def gamma_mark(mark):
    return [[[scale(GAMMA[a], mark[a][r][s]) for s in range(4)]
             for r in range(4)] for a in range(4)]


def mark_sum(left, right):
    return [[[add(left[a][r][s], right[a][r][s]) for s in range(4)]
             for r in range(4)] for a in range(4)]


def partition(exponents, period):
    return sum(pow2(-2 * k * period) for k in exponents)


def inner(left, right, exponents, period, cut):
    total = z()
    for r in range(4):
        for s in range(4):
            weight = pow2(-2 * exponents[s] * (period - cut - 2)
                          -2 * exponents[r] * (cut - 2))
            for a in range(4):
                total = add(total, scale(weight,
                            mul(conj(left[a][r][s]), right[a][r][s])))
    return scale(F(1, period ** 3) / partition(exponents, period), total)


def read(mark, exponents, period, cut, gamma=False):
    value = inner(mark, gamma_mark(mark) if gamma else mark,
                  exponents, period, cut)
    check(value[1] == 0, "Hermitian full-current read is real")
    return value[0]


def reads(mark, exponents, period, cut):
    c2 = read(mark, exponents, period, cut)
    c1 = read(mark, exponents, period, cut, True)
    gp = (read(mark, exponents, period, cut - 1)
          - read(mark, exponents, period, cut + 1)) / 2
    d1 = (read(mark, exponents, period, cut + 1, True)
          - read(mark, exponents, period, cut - 1, True)) / 2
    return c2, c1, gp, d1


def derivative_mark(mark, exponents):
    return [[[scale(sh(exponents[s] - exponents[r], 1), mark[a][r][s])
              for s in range(4)] for r in range(4)] for a in range(4)]


def folded(mark, exponents, period):
    out = []
    norm = F(1, period ** 3) / partition(exponents, period)
    for r in range(4):
        for s in range(r + 1, 4):
            if exponents[r] > exponents[s]:
                r, s = s, r
            b = sum(abs2(mark[a][r][s]) for a in range(4))
            if not b:
                continue
            a = -sum(GAMMA[k] * abs2(mark[k][r][s]) for k in range(4))
            weight = 2 * norm * pow2(-(exponents[r] + exponents[s]) * (period - 4))
            gap = exponents[s] - exponents[r]
            # Equal gaps combine both coherent orientations with a=0.
            out.append((gap, weight * b, weight * a if gap else F(0)))
    return out


def determinant(matrix):
    matrix = [list(row) for row in matrix]
    out = F(1)
    for i in range(len(matrix)):
        pivot = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            return F(0)
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            out = -out
        value = matrix[i][i]
        out *= value
        for j in range(i + 1, len(matrix)):
            factor = matrix[j][i] / value
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= factor * matrix[i][k]
    return out


def source_checks(cache, manifest):
    records = json.loads(manifest.read_text())["sources"]
    for record in records:
        data = (cache / record["filename"]).read_bytes()
        check(len(data) == record["byte_length"], "source length")
        check(hashlib.sha256(data).hexdigest() == record["sha256"], "source SHA256")
        check(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
              == record["git_blob_sha1"], "source Git blob")
    return len(records)


def verify_kernel():
    count = 0
    for first_index in range(4):
        for second_index in range(first_index, 5):
            # log(16)-spaced kernel fixtures keep each half-sum factor rational.
            first, second = 2 * first_index, 2 * second_index
            for H in (F(6), F(13, 2), F(7), F(8)):
                for h in (F(0), F(1, 2), F(1), H - 1, H):
                    qi, qj = sh(first, 1), sh(second, 1)
                    lhs = qi * sh(H * first - h * second, 1)
                    lhs += qj * sh(H * second - h * first, 1)
                    rhs = ((qi + qj) * sh((H - h) * (first + second) / 2, 1)
                           * ch((H + h) * (second - first) / 2, 1)
                           + (qj - qi) * ch((H - h) * (first + second) / 2, 1)
                           * sh((H + h) * (second - first) / 2, 1))
                    base = (qj - qi) * sh(h * (second - first), 1)
                    base += qi * sh((H - h) * first, 1) + qj * sh((H - h) * second, 1)
                    check(lhs == rhs, "exact complete two-energy addition identity")
                    check(lhs >= base, "Wronskian-plus-midpoint kernel lower bound")
                    count += 1
    return count


def verify_fixtures():
    models = []
    for seed in range(8):
        exponents = (0, 1, 2, 4) if seed % 2 else (0, 1, 1, 3)
        vectors = {}
        for edge_index, edge in enumerate(EDGES):
            vectors[edge] = tuple(z(F((seed + 2) * (a + 1) - edge_index, 7 + a),
                                   F((seed % 3) * (edge_index + 1) * (-1) ** a, 11 + a))
                                  for a in range(4))
        models.append((exponents, make_mark(vectors)))
    # Complete two-mode polarized model: every Fock state participates.
    spinor = (z(), z(), z(F(3, 5)), z(F(4, 5)))
    electric = make_mark({(0, 1): spinor})
    magnetic = make_mark({(2, 3): spinor})
    special = mark_sum(electric, magnetic)
    models.append(((0, 1, 2, 4), special))
    cuts_checked = 0
    ordered_history_terms = 0
    for exponents, mark in models:
        for r in range(4):
            for s in range(4):
                vector = tuple(mark[a][r][s] for a in range(4))
                reverse = j_action(tuple(conj(value) for value in vector))
                for a in range(4):
                    check(mark[a][s][r] == reverse[a], "complete native coherent adjunction")
                    check(not abs2(mark[a][r][s]) or PARITY[r] != PARITY[s], "complete odd source")
        for period in (36, 39, 42, 48):
            t, midpoint = F(period, 3), F(period, 2)
            c2t, c1t, gt, dt = reads(mark, exponents, period, t)
            mid = reads(mark, exponents, period, midpoint)
            dmark = derivative_mark(mark, exponents)
            dmid = read(dmark, exponents, period, midpoint)
            terms = folded(mark, exponents, period)
            h = midpoint - t
            check(c2t == sum(b * ch(gap, h) for gap, b, a in terms), "full trace c2 folding")
            check(c1t == sum(a * sh(gap, h) for gap, b, a in terms), "full trace c1 folding")
            check(gt == sum(b * sh(gap, 1) * sh(gap, h) for gap, b, a in terms), "full slope folding")
            check(dt == -sum(a * sh(gap, 1) * ch(gap, h) for gap, b, a in terms), "gamma slope folding")
            check(dmid == sum(b * sh(gap, 1) ** 2 for gap, b, a in terms), "four-step derivative form")
            check(gt > 0 and c2t * gt + c1t * dt > 0, "strict complete scalar slope and Wronskian")
            derivative_energy = gt * read(dmark, exponents, period, t)
            derivative_energy += dt * read(dmark, exponents, period, t, True)
            expansion = F(0)
            for ei, bi, ai in terms:
                for ej, bj, aj in terms:
                    expansion += (bi * bj - ai * aj) * sh(ei, 1) * sh(ej, 1) ** 2 * sh(ei, h) * ch(ej, h)
                    ordered_history_terms += 1
            for i, (ei, bi, ai) in enumerate(terms):
                for ej, bj, aj in terms[i + 1:]:
                    # This symmetric expression is valid in either energy order.
                    expansion -= ai * aj * sh(ei, 1) * sh(ej, 1) * (sh(ej, 1) - sh(ei, 1)) * sh(ej - ei, h)
            check(derivative_energy == expansion, "complete signed derivative energy identity")
            for cut in sorted({t, t + F(1, 2), t + 1, t + 2, midpoint - 1, midpoint}):
                c2, c1, gp, d1 = reads(mark, exponents, period, cut)
                other = reads(mark, exponents, period, midpoint - (cut - t))
                left = gt * c2 + dt * c1
                lower = c2 * gp + c1 * d1 + mid[0] * other[2]
                check(left >= lower > 0, "native inward current lower bound")
                check(left / c2 >= gp + c1 * d1 / c2 + mid[0] * other[2] / c2,
                      "same propagated-current normalization")
                check(c2 * gp + c1 * d1 >= 0, "complete inward Wronskian")
                if cut in (t, midpoint):
                    check(left == lower, "exact equality at both endpoint cuts")
                if cut - t >= 1:
                    check(left >= c2 * gp + c1 * d1 + (cut - t) * mid[0] * dmid,
                          "midpoint derivative lower form with exact cut distance")
                cuts_checked += 1
    exponents, period, cut = (0, 1, 2, 4), 36, F(12)
    c2, c1, gp, d1 = reads(special, exponents, period, cut)
    dmark = derivative_mark(special, exponents)
    signed = gp * read(dmark, exponents, period, cut) + d1 * read(dmark, exponents, period, cut, True)
    wronskian = c2 * gp + c1 * d1
    check(signed == -F(3825, 256) * wronskian < 0, "exact negative derivative-energy diagnostic")
    check(gp < abs(d1), "diagnostic keeps full indefinite Ward matrix")
    source_family = (electric, magnetic, gamma_mark(electric), gamma_mark(magnetic))
    gram = []
    for left in source_family:
        row = []
        for right in source_family:
            value = inner(left, right, exponents, period, cut)
            check(value[1] == 0, "diagnostic four-reader Gram is real")
            row.append(value[0])
        gram.append(row)
    for size in range(1, 5):
        check(determinant([row[:size] for row in gram[:size]]) > 0,
              "complete four-reader Gram strictly positive")
    return len(models), cuts_checked, ordered_history_terms


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-cache", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    sources = source_checks(args.source_cache, here / "inward_current_sources.json")
    kernels = verify_kernel()
    models, cuts, histories = verify_fixtures()
    receipt = {
        "status": "PASS", "exact_assertions": CHECKS,
        "complete_native_four_state_four_output_models": models,
        "cut_comparisons": cuts, "two_energy_kernel_cases": kernels,
        "independent_ordered_history_terms": histories,
        "immutable_sources": sources,
        "negative_derivative_energy_to_W_ratio": "-3825/256",
        "periods": [36, 39, 42, 48],
        "scope": "Finite exact checks of the analytic inward-current theorem; no full interacting gauge integral or B08.3.3 closure."
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    main()
