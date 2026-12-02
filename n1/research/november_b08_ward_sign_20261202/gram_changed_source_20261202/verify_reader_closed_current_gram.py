#!/usr/bin/env python3
"""Exact algebra replay for the original four-reader current Gram.

All six canonical modes, all 64 occupation states and all four spinor
outputs occur in the nonreal paired-density fixture.  The other finite
fixtures check coefficient and Gram identities, not a substitute physical
transfer.  The full Wilson theorem is the analytic proof with its pins.
"""
from pathlib import Path
from itertools import combinations, product
from math import factorial
import argparse
import hashlib
import json
import platform

import sympy as sp


HERE = Path(__file__).resolve().parent
PROOF = HERE / "reader_closed_current_gram.md"
MANIFEST = HERE / "reader_closed_current_sources.json"
MANIFEST_SHA256 = "0fb97ed57956502ff0a8986cd481e1f1c45974e14f997d7114bdf06ed5fceab1"
CHECKS, DETAILS = {}, {}


def check(group, condition, label):
    if not bool(condition):
        raise AssertionError(f"{group}: {label}")
    CHECKS[group] = CHECKS.get(group, 0) + 1


def zero(matrix):
    return all(sp.expand(value) == 0 for value in matrix)


def expanded(matrix):
    return matrix.applyfunc(sp.expand)


def inner(left, right):
    return sp.expand(sum(sp.conjugate(x) * y for x, y in zip(left, right)))


def norm_squared(value):
    return inner(value, value)


def frame():
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    z = sp.zeros(2)
    gamma0 = z.row_join(sp.eye(2)).col_join(sp.eye(2).row_join(z))
    spatial = [z.row_join(sp.I * p).col_join((-sp.I * p).row_join(z))
               for p in pauli]
    coherent_adjoint = z.row_join(epsilon).col_join((-epsilon).row_join(z))
    return epsilon, gamma0, spatial, coherent_adjoint


def coefficients():
    return [sp.Matrix(v) for v in [
        [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1],
        [sp.Rational(3, 5), 0, 4 * sp.I / 5, 0],
        [0, sp.Rational(3, 5), 0, 4 * sp.I / 5],
        [sp.Rational(1, 2), sp.I / 2, -sp.Rational(1, 2), sp.I / 2],
        [sp.Rational(3, 13), sp.Rational(4, 13), 36 * sp.I / 65, 48 * sp.I / 65],
        [1, 1, 0, 0], [0, 0, 1, 1]]]


def combine(columns, values):
    return sum((coefficient * column for coefficient, column in zip(values, columns)),
               sp.zeros(*columns[0].shape))


def check_frame():
    group = "original_spinor_reader_and_adjoint_identities"
    epsilon, gamma0, spatial, adjoint = frame()
    electric = [gamma0 * gamma for gamma in spatial]
    planes = list(combinations(range(3), 2))
    magnetic = [spatial[i] * spatial[k] for i, k in planes]
    creation = epsilon.col_join(sp.zeros(2))
    check(group, gamma0.conjugate().T == gamma0 and gamma0 ** 2 == sp.eye(4),
          "both original gamma0 reader identities")
    check(group, adjoint.conjugate().T * adjoint == sp.eye(4),
          "complete coherent adjoint is unitary")
    check(group, zero(gamma0 * adjoint + adjoint * gamma0),
          "opposite coherent-adjunction sign for the second reader")
    for i, coefficient in enumerate(electric):
        check(group, zero(-coefficient.conjugate() * adjoint - adjoint * coefficient),
              f"native electric adjoint with the Haar minus {i}")
    for plane, coefficient in zip(planes, magnetic):
        check(group, zero(coefficient.conjugate() * adjoint - adjoint * coefficient),
              f"native magnetic adjoint {plane}")
        check(group, zero(gamma0 * coefficient - coefficient * gamma0),
              f"gamma0 commutes with the proper spatial spin generator {plane}")
    for left in electric + magnetic:
        check(group, zero((left * creation)[2:, :]),
              "complete original creation coefficient output slots")
        check(group, zero((gamma0 * left * creation)[:2, :]),
              "reader-transformed creation coefficient output slots")
        for right in electric + magnetic:
            check(group, sp.trace((left * creation).conjugate().T
                                  * gamma0 * right * creation) == 0,
                  "all cross-reader creation traces vanish exactly")
    for ell, e in enumerate(electric):
        for (i, k), b in zip(planes, magnetic):
            expected = -2 * sp.LeviCivita(i, k, ell)
            check(group, sp.trace((e * creation).conjugate().T * b * creation) == expected,
                  "unchanged full-spinor Haar cancellation coefficient")
            check(group, sp.trace((gamma0 * e * creation).conjugate().T
                                  * gamma0 * b * creation) == expected,
                  "the exchanged test copy has the identical coefficient")
    for v in coefficients():
        reflected = sp.diag(1, 1, -1, -1) * v.conjugate()
        check(group, norm_squared(v) == norm_squared(reflected),
              "complete coefficient norm under coherent adjunction")
        check(group, sp.diag(1, 1, -1, -1) * reflected.conjugate() == v,
              "both coefficient adjunctions restore every coefficient")
    return electric, magnetic


def annihilators():
    result = []
    for mode in range(6):
        entries = {}
        for state in range(64):
            if state & (1 << mode):
                entries[state ^ (1 << mode), state] = (-1) ** (
                    state & ((1 << mode) - 1)).bit_count()
        result.append(sp.SparseMatrix(64, 64, entries))
    return result


def complete_density_and_test_vectors(electric, magnetic):
    group = "full_64_state_density_and_higher_hole_reader_tests"
    epsilon, gamma0, _, adjoint = frame()
    c = annihilators()
    for i, j in product(range(6), repeat=2):
        check(group, zero(c[i] * c[j].T + c[j].T * c[i]
                          - (sp.eye(64) if i == j else sp.zeros(64))),
              f"complete canonical CAR {i},{j}")
    b = [sp.Rational(i + 2, 4) for i in range(6)]
    pairing, d_pairing = sp.zeros(64), sp.zeros(64)
    for i, j in combinations(range(6), 2):
        value = sp.Rational(i + j + 1, 17) + sp.I * sp.Rational(i - j, 19)
        derivative = sp.Rational(i + 1, 23) + sp.I * sp.Rational(j + 2, 29)
        pairing -= value * c[i] * c[j]
        d_pairing -= derivative * c[i] * c[j]
    pairing, d_pairing = expanded(pairing), expanded(d_pairing)
    powers = [sp.eye(64)]
    for k in range(1, 5):
        powers.append(expanded(powers[-1] * pairing))
    check(group, zero(powers[4]), "complete pairing exponential terminates")
    check(group, zero(pairing * d_pairing - d_pairing * pairing),
          "complete annihilator pairings commute")
    exponential = expanded(sum((powers[k] / factorial(k) for k in range(4)), sp.zeros(64)))
    middle = sp.diag(*[sp.prod(b[i] for i in range(6) if not state & (1 << i))
                       for state in range(64)])
    variation = sp.Matrix(6, 6, lambda i, j:
                          sp.Rational(i + j + 1, 31) + sp.I * sp.Rational(i - j, 37))
    logarithmic = sp.trace(sp.diag(*[1 / x for x in b]) * variation) * sp.eye(64)
    for i, j in product(range(6), repeat=2):
        logarithmic -= variation[i, j] / b[j] * c[i].T * c[j]
    d_middle = expanded(middle * logarithmic)
    check(group, zero(d_middle - d_middle.conjugate().T),
          "complete noncommuting complementary derivative is Hermitian")
    check(group, not zero(sp.diag(*b) * variation - variation * sp.diag(*b)),
          "one-particle variation is not replaced by an eigenvalue derivative")
    density = expanded(exponential * middle * exponential.conjugate().T)
    d_density = expanded(expanded(d_pairing * density)
                         + expanded(expanded(exponential * d_middle) * exponential.conjugate().T)
                         + expanded(density * d_pairing.conjugate().T))
    check(group, zero(density - density.conjugate().T), "full nonreal paired density adjoint")
    check(group, zero(d_density - d_density.conjugate().T), "full differentiated density adjoint")
    filled = sp.zeros(64, 1)
    filled[63] = 1
    check(group, inner(filled, density * filled) == 1, "exact complete filled coefficient")
    check(group, inner(filled, d_density * filled) == 0, "exact complete derivative coefficient")
    check(group, not zero(density * filled - filled), "higher density components remain")

    full_rows, differentiated_rows, free_rows = [], [], []
    for color in range(3):
        original, differentiated, free = [], [], []
        for output in range(4):
            if output < 2:
                row = sum((epsilon[output, s] * c[2 * color + s]
                           for s in range(2)), sp.zeros(64))
                original.append(row * density * filled)
                differentiated.append(row * d_density * filled)
                free.append(row * filled)
            else:
                row = c[2 * color + output - 2].T
                original.append(density * row * filled)
                differentiated.append(d_density * row * filled)
                free.append(row * filled)
                check(group, zero(original[-1]) and zero(differentiated[-1]),
                      "vanishing output slots follow from the full operator action")
        full_rows.append(original)
        differentiated_rows.append(differentiated)
        free_rows.append(free)

        # Check the complete coherent order, including the entire density
        # derivative, before applying the Clifford matrices or any test.
        for coefficient_density in (density, d_density):
            raw = [sum((epsilon[o, s] * coefficient_density * c[2 * color + s].T
                        for s in range(2)), sp.zeros(64)) if o < 2
                   else c[2 * color + o - 2] * coefficient_density for o in range(4)]
            for o in range(4):
                complete_adjoint = sum((adjoint[o, j] * raw[j] for j in range(4)),
                                       sp.zeros(64))
                check(group, zero(raw[o].conjugate().T - complete_adjoint),
                      "all original coherent orders and their full derivative adjoints")

    beta, gauge_weight, smooth = sp.Rational(7, 3), sp.Rational(2, 5), sp.Rational(3, 7)
    full_e, full_b, test_e, test_b = [sp.zeros(4, 64) for _ in range(4)]
    for output in range(4):
        e, bmark, etest, btest = [sp.zeros(64, 1) for _ in range(4)]
        for direction, color, spinor in product(range(3), range(3), range(4)):
            force = sp.Rational((direction + 2) * (color + 1), 11)
            d_smooth = sp.Rational(2 * direction - color + 1, 13)
            d_scale = sp.Rational(direction + 2 * color + 1, 17)
            coefficient = -sp.conjugate(electric[direction][output, spinor]) / beta
            e += gauge_weight * coefficient * (
                (force * smooth + 2 * d_smooth) * full_rows[color][spinor]
                + smooth * d_scale * differentiated_rows[color][spinor])
            etest += coefficient * (force * smooth + 2 * d_smooth) * free_rows[color][spinor]
        for plane, color, spinor in product(range(3), range(3), range(4)):
            curvature = sp.Rational((plane + 1) * (color + 3), 23)
            coefficient = smooth * curvature * sp.conjugate(magnetic[plane][output, spinor])
            bmark += gauge_weight * coefficient * full_rows[color][spinor]
            btest += coefficient * free_rows[color][spinor]
        full_e[output, :] = e.T
        full_b[output, :] = bmark.T
        test_e[output, :] = etest.T
        test_b[output, :] = btest.T

    full_e, full_b, test_e, test_b = [expanded(column)
                                     for column in (full_e, full_b, test_e, test_b)]
    full_columns = [full_e, full_b, gamma0 * full_e, gamma0 * full_b]
    auxiliary = [test_e, test_b, gamma0 * test_e, gamma0 * test_b]
    for name, column in [("electric", full_e), ("magnetic", full_b)]:
        check(group, zero(column[2:, :]), f"full {name} adjoint output identity")
        check(group, zero((gamma0 * column)[:2, :]), f"full exchanged {name} output identity")
        for holes in (1, 3, 5):
            check(group, any(column[o, state] != 0 for o in range(4) for state in range(64)
                             if 6 - state.bit_count() == holes),
                  f"{name} retains nonzero {holes}-hole matrix elements")
    for i, j in product(range(4), repeat=2):
        check(group, sp.expand(inner(auxiliary[i], full_columns[j])
                              - gauge_weight * inner(auxiliary[i], auxiliary[j])) == 0,
              "full four-reader weighted overlap with all higher terms retained")
        if (i < 2) != (j < 2):
            check(group, inner(full_columns[i], full_columns[j]) == 0,
                  "complete second-test cross-reader overlap is zero")
            check(group, inner(auxiliary[i], auxiliary[j]) == 0,
                  "complete inverse-test cross-reader overlap is zero")
    for i, j in product(range(2), repeat=2):
        check(group, inner(full_columns[i], full_columns[j])
                      == inner(full_columns[i + 2], full_columns[j + 2]),
              "complete high-hole Gram is identical in both copies")
    for values in coefficients():
        reflected = values.conjugate()
        complete = combine(full_columns, reflected)
        original = combine(full_columns[:2], reflected[:2, 0])
        exchanged = combine(full_columns[2:], reflected[2:, 0])
        check(group, sp.expand(norm_squared(complete) - norm_squared(original)
                              - norm_squared(exchanged)) == 0,
              "arbitrary complex complete second-test norm adds exactly")
        trial = combine(auxiliary, reflected)
        check(group, sp.expand(inner(trial, complete)
                              - gauge_weight * norm_squared(trial)) == 0,
              "complete arbitrary-reader test pairing")
    DETAILS.update({"canonical_modes": 6, "complete_fock_states": 64,
                    "spinor_outputs": 4, "independent_reader_columns": 4,
                    "retained_nonzero_hole_degrees": [1, 3, 5],
                    "nonzero_density_entries": sum(value != 0 for value in density),
                    "nonzero_density_derivative_entries": sum(value != 0 for value in d_density)})


def complete_gram_and_positive_forms():
    group = "four_reader_gram_and_original_current_normalization"
    _, gamma0, _, _ = frame()
    # Five complete finite coefficient positions test the Gram identities;
    # these are not chosen Wilson eigenstates or a physical gauge model.
    electric = sp.Matrix(4, 5, lambda a, j:
                         sp.Rational((a + 1) * (j + 2), 7 + a + j)
                         + sp.I * sp.Rational(a - 2 * j, 13 + j))
    magnetic = sp.Matrix(4, 5, lambda a, j:
                         sp.Rational((a + 2) * (j + 1) - 1, 11 + a + j)
                         + sp.I * sp.Rational(2 * a + j, 17 + a))
    columns = [electric, magnetic, gamma0 * electric, gamma0 * magnetic]
    gram = sp.Matrix(4, 4, lambda i, j: inner(columns[i], columns[j]))
    g, h = gram[:2, :2], gram[:2, 2:]
    check(group, zero(g - g.conjugate().T) and zero(h - h.conjugate().T),
          "both complete reader matrices are Hermitian")
    check(group, gram == g.row_join(h).col_join(h.row_join(g)),
          "exact four-by-four Gram includes every reader interference")
    check(group, not zero(h), "the full mixed reader matrix is not silently omitted")
    basis_change = sp.eye(2).row_join(sp.eye(2)).col_join(
        sp.eye(2).row_join(-sp.eye(2)))
    expected = (g + h).row_join(sp.zeros(2)).col_join(sp.zeros(2).row_join(g - h))
    check(group, zero(basis_change.conjugate().T * gram * basis_change - 2 * expected),
          "complete coefficient identity for both original readers")
    for order in range(1, 5):
        check(group, sp.expand(gram[:order, :order].det()) > 0,
              "strict finite four-column coefficient Gram fixture")
    weight = sp.diag(sp.Rational(1, 2), sp.Rational(1, 3), sp.Rational(1, 5),
                     sp.Rational(2, 7), sp.Rational(3, 11))
    marked = sp.Matrix(4, 4, lambda i, j: inner(columns[i], columns[j] * weight))
    check(group, zero(marked[:2, :2] - marked[2:, 2:])
                  and zero(marked[:2, 2:] - marked[2:, :2]),
          "the original cut multiplier preserves the complete reader structure")
    for matrix, label in [(marked, "positive marked form"),
                          (gram / 2 - marked, "positive domination in the full Gram")]:
        for size in range(1, 5):
            for positions in combinations(range(4), size):
                check(group, sp.expand(matrix.extract(positions, positions).det()) >= 0,
                      label)
    for values in coefficients():
        column = combine(columns, values)
        check(group, sp.expand(norm_squared(column) - inner(values, gram * values)) == 0,
              "all arbitrary four-coefficient source interference is retained")
        check(group, sp.expand(inner(column, column * weight)
                              - inner(values, marked * values)) == 0,
              "mixed reader coefficients use the same actual marked quadratic form")
        first = combine(columns[:2], values[:2, 0])
        second = combine(columns[2:], values[2:, 0])
        check(group, sp.expand(norm_squared(column)
                              - 2 * (norm_squared(first) + norm_squared(second))) <= 0,
              "general source upper bound pays the complete factor two")

    original = electric + magnetic
    original_norm = norm_squared(original)
    check(group, original_norm == sp.expand(g[0, 0] + g[1, 1] + g[0, 1] + g[1, 0]),
          "original complete-current denominator keeps electric/magnetic interference")
    check(group, inner(original, gamma0 * original)
                  == sp.expand(h[0, 0] + h[0, 1] + h[1, 0] + h[1, 1]),
          "the original gamma0 reader keeps its signed orientation")
    coefficient = -sp.Rational(1, 7)
    changed = coefficient * electric
    check(group, norm_squared(changed) / original_norm
                  == coefficient ** 2 * g[0, 0] / original_norm,
          "exact scalar electric changed-source ratio without a Gram inverse")
    for readout, block in [(sp.eye(4), g), (gamma0, h)]:
        mixed = inner(original, readout * changed)
        check(group, sp.expand(mixed - coefficient * (block[0, 0] + block[1, 0])) == 0,
              "minus sign in the full scalar changed-current mixed readout")
        check(group, sp.expand(sp.conjugate(mixed) * mixed
                              - coefficient ** 2 * g[0, 0] * original_norm) <= 0,
              "Cauchy retains the actual electric/full-current Gram ratio")

    error = sp.zeros(5)
    for j in range(5):
        error[(j + 1) % 5, j] = sp.Rational(1, j + 3)
    for left_values, right_values in zip(coefficients(), reversed(coefficients())):
        left, right = combine(columns, left_values), combine(columns, right_values)
        mixed = inner(left, right * error.T)
        check(group, sp.expand(sp.conjugate(mixed) * mixed
                              - sp.Rational(1, 9) * norm_squared(left) * norm_squared(right)) <= 0,
              "differently readout-transformed columns retain their own normalizations")
    DETAILS["coefficient_vectors_checked"] = len(coefficients())


def exact_budgets_and_reader_sign():
    group = "unchanged_constants_and_original_reader_sign"
    _, gamma0, _, adjoint = frame()
    z = sp.Matrix([sp.Rational(1, 2) + sp.I / 3, sp.Rational(2, 5),
                   -sp.I * sp.Rational(3, 7), sp.Rational(5, 11) + sp.I / 13])
    reversed_row = adjoint * z.conjugate()
    check(group, norm_squared(reversed_row) == norm_squared(z),
          "complete reversed coherent transition norm")
    check(group, sp.expand(inner(reversed_row, gamma0 * reversed_row)
                          + inner(z, gamma0 * z)) == 0,
          "original reversed reader has the required opposite sign")
    forward, backward = sp.symbols("forward backward", positive=True)
    check(group, sp.expand(forward * inner(z, gamma0 * z)
                          + backward * inner(reversed_row, gamma0 * reversed_row)
                          - (forward - backward) * inner(z, gamma0 * z)) == 0,
          "full trace reader sign agrees with the original folded c1")
    checks = [
        (1 + 1 + sp.Rational(1, 2) > 2, "finite rational proof of log2<1"),
        (sp.Rational(5, 2) ** 9 > 72, "finite rational proof of log72<9"),
        (2 + 18 + 6 + 160 + 6 == 192, "strict full-source upper budget"),
        (22 + 6 + 120 + 6 == 154, "strict left inverse-form upper budget"),
        (192 + 1 < 200, "all four source columns retain the full upper constant"),
        (154 + 1 < 200, "all four source columns retain the inverse constant"),
        (4 * 500 + 40 + 120 == 2160, "unchanged four-test Cauchy exponent"),
        (2 * 50 + 24 == 124, "unchanged inverse and second-test prefactor"),
        (2160 + 124 + 6 < 2400, "unchanged lower-bound weakening"),
        (40 + 200 + 2400 == 2640, "unchanged two separate source-energy constants"),
        (2 * 40 + 6 == 86, "complete original thermal trace-square budget"),
        (2400 + 86 + 2 * 40 == 2566, "actual signed-partition Gram intermediate bound"),
        (2566 - 4 * 2640 + 1 == -7993,
         "original spatial normalization in the all-cutoff Gram floor"),
        (sp.Rational(16, 5) * 2640 + sp.Rational(39, 2) == sp.Rational(16935, 2),
         "unchanged actual plaquette constant"),
        (sp.Rational(16, 5) * 80 + sp.Rational(9, 2) == sp.Rational(521, 2),
         "unchanged actual plaquette logarithmic coefficient"),
        (7 + sp.Rational(1, 2592) < 8,
         "full original mass search interval remains admitted"),
        (1 + sp.Rational(-3, 4) == sp.Rational(1, 4),
         "same complete one-particle gap"),
    ]
    for condition, label in checks:
        check(group, condition, label)
    n = sp.symbols("n", real=True)
    check(group, sp.expand(sp.Rational(16, 5) * (n / 3 - 2)
                          - (n - 4) - (n - 36) / 15) == 0,
          "both original arcs give the same 16/5 at every admitted cutoff")


def verify_sources(cache):
    group = "immutable_sources"
    raw = MANIFEST.read_bytes()
    check(group, hashlib.sha256(raw).hexdigest() == MANIFEST_SHA256,
          "fixed source manifest hash")
    sources = json.loads(raw)["sources"]
    for item in sources:
        data = (cache / item["commit"] / item["path"]).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        check(group, blob == item["git_blob_sha1"] and len(data) == item["bytes"]
                      and hashlib.sha256(data).hexdigest() == item["sha256"], item["path"])
    DETAILS["immutable_source_files"] = len(sources)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path, required=True)
    parser.add_argument("--write-receipt", type=Path)
    args = parser.parse_args()
    verify_sources(args.source_cache)
    electric, magnetic = check_frame()
    complete_density_and_test_vectors(electric, magnetic)
    complete_gram_and_positive_forms()
    exact_budgets_and_reader_sign()
    receipt = {
        "status": "PASS", "assertions": sum(CHECKS.values()), "groups": CHECKS,
        "details": DETAILS, "python": platform.python_version(), "sympy": sp.__version__,
        "scope": "Complete finite algebra and rational budgets for the actual four-reader source theorem; no physical mode deletion, gauge quadrature, negative Ward sign or scoring claim",
        "proof_sha256": hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_manifest_sha256": hashlib.sha256(MANIFEST.read_bytes()).hexdigest(),
        "command": "python3 -I -B verify_reader_closed_current_gram.py --source-cache SOURCE_CACHE",
    }
    output = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    if args.write_receipt:
        args.write_receipt.write_text(output)
    print(output, end="")


if __name__ == "__main__":
    main()
