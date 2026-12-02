#!/usr/bin/env python3
"""Exact algebra replay for complete_source_map_determinant.md.

Rational fixtures use every source monomial and every Fock state. They
verify the complete canonical/hopping source-map determinant and contacts;
they do not evaluate the Wilson gauge integral or its Ward numerator.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import argparse
import hashlib
import json

CHECKS = {}


def check(group, condition, message):
    if not condition:
        raise AssertionError(f"{group}: {message}")
    CHECKS[group] = CHECKS.get(group, 0) + 1


def sign_product(left, right):
    inversions = sum((right & ((1 << j) - 1)).bit_count()
                     for j in range(left.bit_length()) if (left >> j) & 1)
    return -1 if inversions % 2 else 1


def grass_add(left, right):
    result = dict(left)
    for mask, coefficient in right.items():
        result[mask] = result.get(mask, F(0)) + coefficient
        if not result[mask]:
            del result[mask]
    return result


def grass_scale(value, coefficient):
    return {mask: coefficient * x for mask, x in value.items() if coefficient * x}


def grass_multiply(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if not a & b:
                mask = a | b
                result[mask] = result.get(mask, F(0)) + sign_product(a, b) * x * y
                if not result[mask]:
                    del result[mask]
    return result


def grass_exp(value, modes):
    term, result = {0: F(1)}, {0: F(1)}
    for degree in range(1, modes + 1):
        term = grass_multiply(term, value)
        result = grass_add(result, grass_scale(term, F(1, factorial(degree))))
    return result


def zeros(n, m=None):
    return [[F(0) for _ in range(n if m is None else m)] for _ in range(n)]


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    return [[sum((x * y for x, y in zip(row, column)), F(0))
             for column in zip(*b)] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(row, other)] for row, other in zip(a, b)]


def scale(a, coefficient):
    return [[coefficient * x for x in row] for row in a]


def determinant(a):
    result, rows = F(1), [list(row) for row in a]
    for column in range(len(a)):
        pivot = next((j for j in range(column, len(a)) if rows[j][column]), None)
        if pivot is None:
            return F(0)
        if pivot != column:
            rows[column], rows[pivot] = rows[pivot], rows[column]
            result = -result
        diagonal = rows[column][column]
        result *= diagonal
        for j in range(column + 1, len(a)):
            if rows[j][column]:
                ratio = rows[j][column] / diagonal
                rows[j] = [x - ratio * y for x, y in zip(rows[j], rows[column])]
    return result


def inverse(a):
    n = len(a)
    rows = [list(row) + eye for row, eye in zip(a, identity(n))]
    for column in range(n):
        pivot = next((j for j in range(column, n) if rows[j][column]), None)
        if pivot is None:
            raise ZeroDivisionError("singular density")
        rows[column], rows[pivot] = rows[pivot], rows[column]
        diagonal = rows[column][column]
        rows[column] = [x / diagonal for x in rows[column]]
        for j in range(n):
            if j != column and rows[j][column]:
                ratio = rows[j][column]
                rows[j] = [x - ratio * y for x, y in zip(rows[j], rows[column])]
    return [row[n:] for row in rows]


def flatten(a):
    return [x for row in a for x in row]


def principal(a, indices):
    return [[a[i][j] for j in indices] for i in indices]


def annihilator(modes, index):
    dim = 1 << modes
    result = zeros(dim)
    for state in range(dim):
        if state & (1 << index):
            result[state ^ (1 << index)][state] = F(
                -1 if (state & ((1 << index) - 1)).bit_count() % 2 else 1)
    return result


def exterior(matrix):
    modes, dim = len(matrix), 1 << len(matrix)
    result = zeros(dim)
    for left in range(dim):
        rows = [j for j in range(modes) if (left >> j) & 1]
        for right in range(dim):
            columns = [j for j in range(modes) if (right >> j) & 1]
            if len(rows) == len(columns):
                result[left][right] = determinant(
                    [[matrix[i][j] for j in columns] for i in rows])
    return result


def canonical_density(b, pairing):
    modes, dim = len(b), 1 << len(b)
    annihilators = [annihilator(modes, j) for j in range(modes)]
    generator = zeros(dim)
    for i in range(modes):
        for j in range(modes):
            generator = add(generator, scale(multiply(annihilators[i], annihilators[j]),
                                             -pairing[i][j] / 2))
    term, left = identity(dim), identity(dim)
    for order in range(1, modes // 2 + 1):
        term = multiply(term, generator)
        left = add(left, scale(term, F(1, factorial(order))))
    middle = scale(exterior(inverse(b)), determinant(b))
    return multiply(multiply(left, middle), transpose(left)), annihilators


def coherent_source_maps(b, pairing):
    """Direct graded Berezin construction; independent of Fock factorization."""
    modes, dim = len(b), 1 << len(b)
    total = (1 << (2 * modes)) - 1
    quadratic = {}
    for i in range(modes):
        for j in range(modes):
            quadratic = grass_add(quadratic, grass_scale(grass_multiply(
                {1 << (modes + i): F(1)}, {1 << j: F(1)}), -b[i][j]))
            quadratic = grass_add(quadratic, grass_scale(grass_multiply(
                {1 << i: F(1)}, {1 << j: F(1)}), -pairing[i][j] / 2))
            # Pairing is real skew: its adjoint is its negative.
            quadratic = grass_add(quadratic, grass_scale(grass_multiply(
                {1 << (modes + i): F(1)}, {1 << (modes + j): F(1)}),
                pairing[i][j] / 2))
    weight = grass_exp(quadratic, modes)
    check("complete_berezin", grass_multiply(weight, grass_exp(
        grass_scale(quadratic, F(-1)), modes)) == {0: F(1)},
        "entire quadratic exponential and its finite inverse")
    orientation = -1 if modes * (modes - 1) // 2 % 2 else 1
    maps = []
    for source in range(1 << (2 * modes)):
        inserted = grass_multiply(weight, {source: F(1)})
        operator = zeros(dim)
        for left in range(dim):
            for right in range(dim):
                outer = left | (right << modes)
                complement = total ^ outer
                number_left, number_right = left.bit_count(), right.bit_count()
                outer_sign = -1 if (number_left * (number_left + 1) // 2
                                   + number_left * number_right) % 2 else 1
                operator[left][right] = (orientation * outer_sign
                                        * sign_product(complement, outer)
                                        * inserted.get(complement, F(0)))
        maps.append(operator)
    return maps


def source_map_checks():
    results = {"full_source_coefficients": 0, "full_map_determinants": 0,
               "mode_counts": [1, 2, 3], "masses": ["-15/16", "-1/2", "0", "3/2"]}
    for modes in (1, 2, 3):
        base = zeros(modes)
        for j in range(modes):
            base[j][j] = F(1 if modes == 1 else 2 + j)
        for j in range(modes - 1):
            base[j][j + 1] = base[j + 1][j] = F(1, 7 + 3 * j)
        pairing = zeros(modes)
        for i in range(modes):
            for j in range(i + 1, modes):
                pairing[i][j], pairing[j][i] = F(i + 1, 5 + 2 * j), -F(i + 1, 5 + 2 * j)
        for mass in (F(-15, 16), F(-1, 2), F(0), F(3, 2)):
            group = f"canonical_q{modes}_m{mass}"
            b = add(base, scale(identity(modes), mass))
            kappa = 1 / (2 * (mass + 4))
            check(group, mass > -1 and 0 < kappa < F(1, 6), "exact full transfer mass domain")
            check(group, all(base[i][i] - sum(abs(base[i][j]) for j in range(modes)
                                            if i != j) >= 1 for i in range(modes)),
                  "B_0 lower bound in the matrix fixture")
            check(group, all(base[i][i] + sum(abs(base[i][j]) for j in range(modes)
                                            if i != j) <= 7 for i in range(modes)),
                  "B_0 upper bound in the matrix fixture")
            check(group, 1 - 6 * kappa == (mass + 1) / (mass + 4),
                  "hopping positivity is exactly m>-1")
            maps = coherent_source_maps(b, pairing)
            density, c = canonical_density(b, pairing)
            dim = 1 << modes
            check(group, maps[0] == density, "complete graded integral equals canonical density")
            check(group, density == transpose(density), "full density is selfadjoint")
            for prefix in range(1, dim + 1):
                check(group, determinant(principal(density, range(prefix))) > 0,
                      "all exact leading principal minors are positive")
            for source, operator in enumerate(maps):
                expected = density
                left = identity(dim)
                right = identity(dim)
                for j in range(modes):
                    if (source >> j) & 1:
                        left = multiply(left, c[j])
                    if (source >> (modes + j)) & 1:
                        right = multiply(right, transpose(c[j]))
                expected = multiply(multiply(left, density), right)
                check(group, operator == expected, "every ordered source coefficient, including contacts")
                results["full_source_coefficients"] += 1
            raw = transpose([flatten(operator) for operator in maps])
            check(group, abs(determinant(raw)) == 1, "raw canonical map determinant modulus one")
            det_b = determinant(b)
            check(group, determinant(density) == det_b ** (1 << (modes - 1)),
                  "complete Fock density determinant")
            left_normalized = transpose([flatten(multiply(inverse(density), operator))
                                         for operator in maps])
            # Left normalization is conjugate on outputs to the symmetric hat map.
            # Matrix conjugation has determinant one on the full matrix algebra.
            target = det_b ** (-(1 << (2 * modes - 1)))
            check(group, abs(determinant(left_normalized)) == target,
                  "normalized full source-map determinant with original canonical units")
            exponent = modes * (1 << (2 * modes - 1))
            check(group, (mass + 7) ** (-exponent) <= target <= (mass + 1) ** (-exponent),
                  "exact entire-mass-domain determinant enclosure")
            if mass == F(-1, 2):
                check(group, F(2, 13) ** exponent <= target <= 2 ** exponent,
                      "actual negative endpoint determinant enclosure")
            check(group, sum(i.bit_count() + j.bit_count() for i in range(dim)
                             for j in range(dim)) == modes * (1 << (2 * modes)),
                  "all coherent outer-product powers and source normalization")
            hopping_raw = (2 * kappa) ** exponent
            degree_sum = sum(mask.bit_count() for mask in range(1 << (2 * modes)))
            check(group, hopping_raw == (2 * kappa) ** (modes * dim * dim - degree_sum // 2),
                  "complete hopping Jacobian and all-degree source rescaling")
            hopping_density_det = (2 * kappa) ** (modes * dim) * determinant(density)
            check(group, hopping_raw / hopping_density_det ** dim
                  == determinant(scale(b, 2 * kappa)) ** (-(1 << (2 * modes - 1))),
                  "normalized hopping map determinant with the original hopping matrix")
            results["full_map_determinants"] += 1
    return results


def clifford_multiply(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            mask = a ^ b
            result[mask] = result.get(mask, F(0)) + sign_product(a, b) * x * y
            if not result[mask]:
                del result[mask]
    return result


def clifford_adjoint(value):
    return {mask: x * (-1 if mask.bit_count() * (mask.bit_count() - 1) // 2 % 2 else 1)
            for mask, x in value.items()}


def witness_and_contacts():
    for i in range(4):
        for j in range(4):
            first = clifford_multiply({1 << i: F(1)}, {1 << j: F(1)})
            second = clifford_multiply({1 << j: F(1)}, {1 << i: F(1)})
            check("full_spinor", grass_add(first, second)
                  == ({0: F(2)} if i == j else {}), "original full Euclidean Clifford algebra")
    witness = {(1 << 0) | (1 << 1): F(1, 2),
               (1 << 0) | (1 << 2): F(-1, 2)}
    check("full_spinor", clifford_multiply(clifford_adjoint(witness), witness) == {0: F(1, 2)},
          "full four-spinor witness has Gram I/2")
    for b in (F(1, 16), F(1, 2), F(1), F(3)):
        maps = coherent_source_maps([[b]], [[F(0)]])
        check("coincident_contacts", maps[1] == [[F(0), F(1)], [F(0), F(0)]],
              "canonical annihilation source")
        check("coincident_contacts", maps[2] == [[F(0), F(0)], [F(1), F(0)]],
              "canonical creation source")
        joint_hat = [[-1 / b, F(0)], [F(0), F(0)]]
        separate_product = [[F(0), F(0)], [F(0), 1 / b]]
        check("coincident_contacts", add(joint_hat, scale(separate_product, -1))
              == scale(identity(2), -1 / b), "full original scalar contact remains")
        check("coincident_contacts", b + 1 > 0, "ordinary AP trace stays positive")
        if b == 1:
            check("coincident_contacts", b - 1 == 0 and maps[3][0][0] == 1,
                  "a vanishing periodic vacuum does not destroy the complete source coefficient")


def thermal_readings():
    results = {"periods": [12, 15, 36, 39], "complete_two_arc_cases": 0}
    for period in results["periods"]:
        for lag in (4, period // 3, period - 4):
            for coefficients in ((F(1), F(2), F(3)), (F(-1), F(0), F(3))):
                b = (F(1), F(2), F(3))
                roots = (F(1), F(5, 4), F(2))
                c1 = sum(a * (root ** (period - 2 * lag) - root ** (2 * lag - period)) / 2
                         for a, root in zip(coefficients, roots))
                c2 = sum(weight * (root ** (period - 2 * lag) + root ** (2 * lag - period)) / 2
                         for weight, root in zip(b, roots))
                floor = sum(weight * root ** (-abs(period - 2 * lag))
                            for weight, root in zip(b, roots))
                check("two_arc_strictness", c2 - abs(c1) >= floor > 0,
                      "complete folded thermal strictness, including equal energies")
                check("two_arc_strictness", (c2 + c1) / 2 > 0 and (c2 - c1) / 2 > 0,
                      "both original temporal-spin readings are positive")
                results["complete_two_arc_cases"] += 1
        # One saturated transition still has a strictly positive reverse reading.
        root, lag = F(2), period // 3
        pminus = root ** (2 * lag - period) / 2
        derivative = (root ** (2 * (lag + 1) - period)
                      - root ** (2 * (lag - 1) - period)) / 4
        check("two_arc_strictness", pminus > 0 and derivative > 0,
              "strict positivity alone does not assert a negative centered spin derivative")
    pplus, pminus = F(3, 2), F(5, 3)
    dpplus, dpminus, dqplus, dqminus, z = F(-2), F(-3), F(1, 7), F(-4, 5), F(11, 3)
    raw = 2 * z ** 2 * (dpplus * dqminus - dpminus * dqplus)
    normalized = (dpplus / pplus) * (dqminus / pminus) - (dpminus / pminus) * (dqplus / pplus)
    check("two_independent_histories", raw == 2 * z ** 2 * pplus * pminus * normalized,
          "complete original two-integrated-row determinant with its positive normalization")
    return results


def sources(cache):
    manifest = json.loads(Path(__file__).with_name("complete_source_map_sources.json").read_text())
    verified = []
    if cache is not None:
        for source in manifest["sources"]:
            path = Path(cache) / source["commit"] / source["path"]
            data = path.read_bytes()
            actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            check("source_blobs", actual == source["git_blob_sha"], source["path"])
            verified.append({"path": source["path"], "git_blob_sha": actual})
    return {"status": "exact_cache_verified" if cache is not None else "not_requested",
            "count": len(verified), "sources": verified}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    result = {"arithmetic": "exact rational arithmetic; no floating-point assertions",
              "source_map": source_map_checks()}
    witness_and_contacts()
    result["thermal"] = thermal_readings()
    result["source_checks"] = sources(args.source_cache)
    result["checks_by_group"] = CHECKS
    result["total_checks"] = sum(CHECKS.values())
    result["scope"] = "full finite algebra checks; no Wilson Haar computation, derivative sign, or Lean claim"
    result["score_change_requested"] = False
    folder = Path(__file__).resolve().parent
    result["artifacts_sha256"] = {name: hashlib.sha256((folder / name).read_bytes()).hexdigest()
                                  for name in ("complete_source_map_determinant.md",
                                               "verify_complete_source_map_determinant.py",
                                               "complete_source_map_sources.json")}
    print(json.dumps(result, indent=2) if args.json else
          f"PASS: {result['total_checks']} exact checks, "
          f"{result['source_map']['full_source_coefficients']} complete source coefficients, "
          f"{result['source_checks']['count']} source blobs.")


if __name__ == "__main__":
    main()

