#!/usr/bin/env python3
"""Exact finite replay for multiregion_all_field_locality.md.

All arithmetic uses rational real and imaginary parts. The Gaussian fixtures
test identities of the native full border, not the Wilson Haar integral.
The analytic bounds in the note are proved there, not inferred from sampling.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from math import factorial
from pathlib import Path
from random import Random


@dataclass(frozen=True)
class Q:
    real: F = F(0)
    imag: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "real", F(self.real))
        object.__setattr__(self, "imag", F(self.imag))

    def __add__(self, other):
        other = q(other)
        return Q(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.real, -self.imag)

    def __sub__(self, other):
        return self + (-q(other))

    def __rsub__(self, other):
        return q(other) - self

    def __mul__(self, other):
        other = q(other)
        return Q(self.real * other.real - self.imag * other.imag,
                 self.real * other.imag + self.imag * other.real)

    __rmul__ = __mul__

    def conjugate(self):
        return Q(self.real, -self.imag)

    def square_norm(self):
        return self.real ** 2 + self.imag ** 2

    def __truediv__(self, other):
        other = q(other)
        numerator = self * other.conjugate()
        denominator = other.square_norm()
        return Q(numerator.real / denominator, numerator.imag / denominator)

    def __rtruediv__(self, other):
        return q(other) / self

    def __bool__(self):
        return bool(self.real or self.imag)

    def __str__(self):
        return f"({self.real})+({self.imag})i"


def q(value):
    return value if isinstance(value, Q) else Q(F(value))


ONE, ZERO, I = Q(1), Q(), Q(0, 1)
CHECKS = {}


def check(group, condition, detail):
    if not condition:
        raise AssertionError(f"{group}: {detail}")
    CHECKS[group] = CHECKS.get(group, 0) + 1


def zeros(n, m=None):
    return [[ZERO for _ in range(n if m is None else m)] for _ in range(n)]


def identity(n):
    return [[q(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def adjoint(a):
    return [[v.conjugate() for v in row] for row in transpose(a)]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(a, c):
    return [[q(c) * x for x in row] for row in a]


def multiply(a, b):
    return [[sum((x * y for x, y in zip(ar, bc)), ZERO)
             for bc in transpose(b)] for ar in a]


def inverse(a):
    n = len(a)
    rows = [list(row) + eye for row, eye in zip(a, identity(n))]
    for j in range(n):
        pivot = next((k for k in range(j, n) if rows[k][j]), None)
        if pivot is None:
            raise ZeroDivisionError("singular matrix")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        coefficient = rows[j][j]
        rows[j] = [x / coefficient for x in rows[j]]
        for k in range(n):
            if k != j and rows[k][j]:
                coefficient = rows[k][j]
                rows[k] = [x - coefficient * y
                           for x, y in zip(rows[k], rows[j])]
    return [row[n:] for row in rows]


def determinant(a):
    n = len(a)
    rows, result = [list(row) for row in a], ONE
    for j in range(n):
        pivot = next((k for k in range(j, n) if rows[k][j]), None)
        if pivot is None:
            return ZERO
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            result = -result
        coefficient = rows[j][j]
        result *= coefficient
        for k in range(j + 1, n):
            if rows[k][j]:
                factor = rows[k][j] / coefficient
                rows[k] = [x - factor * y
                           for x, y in zip(rows[k], rows[j])]
    return result


def skew_pair(a, i, j, value):
    a[i][j], a[j][i] = q(value), -q(value)


def border(a, u, f):
    n, s = len(a), len(f)
    out = zeros(n + s)
    for i in range(n):
        for j in range(n):
            out[i][j] = a[i][j]
        for j in range(s):
            out[i][n + j], out[n + j][i] = u[i][j], -u[i][j]
    for i in range(s):
        for j in range(s):
            out[n + i][n + j] = f[i][j]
    return out


def pfaffian(a):
    if len(a) % 2:
        raise ValueError("odd Pfaffian dimension")

    @lru_cache(None)
    def recurse(indices):
        if not indices:
            return ONE
        i = indices[0]
        result = ZERO
        for position in range(1, len(indices)):
            j = indices[position]
            if a[i][j]:
                term = a[i][j] * recurse(indices[1:position]
                                          + indices[position + 1:])
                result += term if position % 2 else -term
        return result

    return recurse(tuple(range(len(a))))


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return tuple(p)


def poly_add(p, r):
    out = [ZERO] * max(len(p), len(r))
    for j, v in enumerate(p):
        out[j] += v
    for j, v in enumerate(r):
        out[j] += v
    return trim(out)


def cross_polynomial(a, labels):
    @lru_cache(None)
    def recurse(indices):
        if not indices:
            return (ONE,)
        i, result = indices[0], (ZERO,)
        for position in range(1, len(indices)):
            j = indices[position]
            if not a[i][j]:
                continue
            rest = recurse(indices[1:position] + indices[position + 1:])
            coefficient = a[i][j] if position % 2 else -a[i][j]
            term = tuple(coefficient * v for v in rest)
            if labels[i] != labels[j]:
                term = (ZERO,) + term
            result = poly_add(result, term)
        return result

    return recurse(tuple(range(len(a))))


def value(p, z):
    result = ZERO
    for v in reversed(p):
        result = result * z + v
    return result


def source_border(a, rows):
    return border(a, transpose(rows) if rows else zeros(len(a), 0),
                  zeros(len(rows)))


def tensor_spin(site):
    n = len(site)
    return [[site[i // 2][j // 2] if i % 2 == j % 2 else ZERO
             for j in range(2 * n)] for i in range(2 * n)]


def rational_gaussian(masses, weights, mixed):
    """Self-dual Hermitian H, real nonprojective J, and unitary skew B."""
    n = len(masses)
    site = [[q(masses[i]) if i == j else ZERO for j in range(n)]
            for i in range(n)]
    if mixed:
        rotation = identity(n)
        rotation[0][0] = rotation[1][1] = q(F(3, 5))
        rotation[0][1], rotation[1][0] = q(F(4, 5)), q(F(-4, 5))
        site = multiply(multiply(rotation, site), transpose(rotation))
    h = tensor_spin(site)
    j = [[q(weights[i // 2]) if i == k else ZERO
          for k in range(2 * n)] for i in range(2 * n)]
    b = zeros(2 * n)
    for k in range(n):
        skew_pair(b, 2 * k, 2 * k + 1, 1)
    charge = scale(b, -I)
    g = add(h, scale(multiply(j, transpose(j)), I))
    a_star = multiply(charge, g)
    a = multiply(charge, h)
    d = scale(multiply(multiply(transpose(j), inverse(g)), j), I)
    return a, a_star, j, b, d


def constants():
    group = "explicit_constants"
    check(group, F(8, 7) * F(1, 8) == F(1, 7), "weighted D perturbation")
    check(group, 1 / (1 - F(1, 2) * (1 + F(1, 7))) == F(7, 3),
          "inner weighted inverse")
    check(group, F(8, 7) + F(8, 7) ** 2 * F(7, 3) == F(88, 21),
          "weighted complete covariance")
    check(group, 1 + 2 == 3, "unweighted complete covariance")
    check(group, 4 * F(88, 21) == F(352, 21), "collective region cuts")
    check(group, 3 + F(352, 21) == F(415, 21) < 20, "Cauchy circle")
    check(group, 1 - F(5, 4) ** 2 / 2 == F(7, 32), "outer damping")
    check(group, F(7, 32) / 2 == F(7, 64), "full trace conversion")
    # e < 3 follows from the displayed factorial bound and its geometric sum.
    for n in range(2, 33):
        check(group, factorial(n) >= 2 ** (n - 1), "exponential-series bound")
    check(group, factorial(3) > 2 ** 2, "strict exponential bound")
    check(group, 3 < F(4, 3) ** 4, "e^(1/4) < 4/3 follows from e < 3")
    check(group, 4 * 3 * F(4, 3) == 16 < 20, "outer constant below 20")
    check(group, F(1, 2) < 1 < F(5, 4) and F(5, 4) / F(1, 2) == F(5, 2),
          "three-circle radii and exact logarithm arguments")


def gaussian_borders():
    rng = Random(20261202)
    results = {"endpoint_borders": 0, "singular_saturations": 0,
               "complete_contact_controls": 0, "inner_schur_comparisons": 0,
               "empty_active_borders": 0, "nonzero_vacuum_signs": []}
    fixtures = [((F(0), F(2, 3), F(-1, 2)), False),
                ((F(0), F(2, 3), F(-1, 2)), True),
                ((F(1, 4), F(2, 3), F(-1, 2)), True),
                ((F(1, 4), F(2, 3), F(1, 2)), True)]
    for number, (masses, mixed) in enumerate(fixtures):
        group = f"native_gaussian_{number}"
        a, ast, j, b, d = rational_gaussian(masses, [F(1, 2), F(2, 3), F(1)], mixed)
        n = len(a)
        ast_inv, b_inv = inverse(ast), inverse(b)
        k0 = scale(b_inv, -1)
        k1 = multiply(add(identity(n), scale(d, -1)), k0)
        check(group, add(ast, scale(multiply(multiply(j, b), transpose(j)), -1)) == a,
              "original A = A_* - J B J^T")
        check(group, transpose(ast) == scale(ast, -1), "regular skew matrix")
        check(group, bool(determinant(ast)), "only regular matrix must invert")
        check(group, multiply(adjoint(d), d) == scale(add(d, adjoint(d)), F(1, 2)),
              "D dagger D = Re D")
        check(group, multiply(d, adjoint(d)) == multiply(adjoint(d), d), "D normal")
        unitary = add(identity(n), scale(d, -2))
        check(group, multiply(adjoint(unitary), unitary) == identity(n),
              "I - 2D unitary")
        check(group, k1 == add(k0, multiply(multiply(transpose(j), ast_inv), j)),
              "analytic K(1) equals the native reduced block")
        vacuum = pfaffian(a) / pfaffian(scale(b, -I))
        check(group, not vacuum.imag, "charge-normalized vacuum orientation is real")
        if vacuum:
            results["nonzero_vacuum_signs"].append(1 if vacuum.real > 0 else -1)
        random_rows = lambda count: [[Q(F(rng.randint(-2, 2), 3),
                                            F(rng.randint(-1, 1), 5))
                                     for _ in range(n)] for _ in range(count)]
        row_lists = [[], identity(n)[:2], random_rows(2), random_rows(4), identity(n)]
        row_lists.append([identity(n)[0], identity(n)[0]])
        for row_index, rows in enumerate(row_lists):
            u = multiply(multiply(transpose(j), ast_inv), transpose(rows)) if rows else zeros(n, 0)
            f = multiply(multiply(rows, ast_inv), transpose(rows)) if rows else []
            native = pfaffian(source_border(a, rows))
            reduced = border(k1, u, f)
            restored = pfaffian(ast) * pfaffian(reduced) / pfaffian(k0)
            check(group, native == restored, "complete native source border at z=1")
            results["endpoint_borders"] += 1
            if row_index == len(row_lists) - 1:
                check(group, not native, "dependent original rows give exactly zero")
            if not pfaffian(a) and native:
                results["singular_saturations"] += 1
                check(group, not determinant(k1), "physical singular block retained")
            if rows and pfaffian(reduced) != pfaffian(border(k1, u, zeros(len(rows)))):
                results["complete_contact_controls"] += 1
            complete = cross_polynomial(reduced, [0] * n + [1] * len(rows))
            check(group, value(complete, ONE) == pfaffian(reduced),
                  "all contact/active subsets sum to the full coefficient")
            check(group, all(not complete[k] for k in range(1, len(complete), 2)),
                  "only even active source subsets occur")
            for z in (ZERO, q(F(1, 3)), Q(0, F(1, 4))):
                kz = multiply(add(identity(n), scale(d, -z)), k0)
                check(group, transpose(kz) == scale(kz, -1), "complex family is skew")
                check(group, pfaffian(kz) * pfaffian(kz)
                      == pfaffian(k0) * pfaffian(k0)
                      * determinant(add(identity(n), scale(d, -z))),
                      "squared paired vacuum polynomial")
                covariance = add(f, multiply(multiply(transpose(u), inverse(kz)), u)) if rows else []
                check(group, pfaffian(border(kz, u, f)) == pfaffian(kz) * pfaffian(covariance),
                      "complete inner covariance includes regular contacts")
                results["inner_schur_comparisons"] += 1
        # Exact Gram-volume restoration under complex changes within each group.
        rows = identity(n)[:4]
        change = [[Q(2, 1), q(F(1, 3)), ZERO, ZERO],
                  [ZERO, q(F(3, 2)), ZERO, ZERO],
                  [ZERO, ZERO, q(F(2, 3)), Q(0, 1)],
                  [ZERO, ZERO, ZERO, Q(1, -1)]]
        changed = multiply(change, rows)
        check(group, pfaffian(source_border(a, changed))
              == determinant(change) * pfaffian(source_border(a, rows)),
              "ordered coefficient transforms by the full row determinant")
        check(group, determinant(multiply(changed, adjoint(changed)))
              == q(determinant(change).square_norm()), "exact squared Gram volume")
    check("native_controls", results["singular_saturations"] > 0,
          "singular physical vacua have nonzero saturated source coefficients")
    check("native_controls", results["complete_contact_controls"] > 0,
          "dropping regular contacts changes actual fixture coefficients")
    check("native_controls", set(results["nonzero_vacuum_signs"]) == {-1, 1},
          "both nonzero charge-normalized vacuum signs are retained")
    # With no active sites the full source function is the regular covariance.
    a = zeros(4)
    skew_pair(a, 0, 1, Q(1, F(1, 3)))
    skew_pair(a, 2, 3, Q(F(-2, 5), 1))
    ainv = inverse(a)
    for rows in ([], identity(4)[:2], identity(4)):
        f = multiply(multiply(rows, ainv), transpose(rows)) if rows else []
        check("empty_active", pfaffian(source_border(a, rows))
              == pfaffian(a) * pfaffian(border([], [], f)),
              "empty active Pfaffian is one and all source contacts remain")
        results["empty_active_borders"] += 1
    return results


def region_checks():
    rng = Random(94152)
    patterns = [[0, 1], [0, 0, 0, 1], [0, 1, 2, 2], [0, 0, 1, 1],
                [0, 1, 2, 3], [0, 0, 0, 1, 2, 3],
                [0, 1, 2, 3, 4, 5], [0, 0, 0, 1, 2, 3, 4, 5]]
    results = {"region_fixtures": 0, "bipartitions": 0, "sharp_h": []}
    for labels in patterns:
        group = "odd_region_and_bipartition"
        n, count = len(labels), max(labels) + 1
        h = sum(labels.count(label) % 2 for label in range(count)) // 2
        a = zeros(n)
        for i in range(n):
            for j in range(i + 1, n):
                skew_pair(a, i, j, F(rng.randint(-5, 5), 32))
        p = cross_polynomial(a, labels)
        check(group, all(not p[k] for k in range(min(h, len(p))))
              and (len(p) >= h or not any(p)), "complete Pfaffian order is at least h")
        check(group, value(p, ONE) == pfaffian(a), "no pairing deleted at endpoint")
        cut_sum = zeros(n)
        for mask in range(1 << count):
            results["bipartitions"] += 1
            for i in range(n):
                for j in range(n):
                    if ((mask >> labels[i]) & 1) and not ((mask >> labels[j]) & 1):
                        cut_sum[i][j] += a[i][j]
        target = [[a[i][j] if labels[i] != labels[j] else ZERO
                   for j in range(n)] for i in range(n)]
        check(group, scale(cut_sum, F(4, 1 << count)) == target,
              "four times fair rectangular cut average is the entire cross block")
        diag_bound = max(sum(abs(a[i][j].real) for j in range(n)
                             if labels[i] == labels[j]) for i in range(n))
        cross_bound = max(sum(abs(a[i][j].real) for j in range(n)
                              if labels[i] != labels[j]) for i in range(n))
        for radius in (F(2), F(3), F(5, 2)):
            envelope = (diag_bound + radius * cross_bound) ** (n // 2) / radius ** h
            check(group, value(p, ONE).square_norm() <= envelope ** 2,
                  "finite Cauchy-circle bound with all contacts retained")
        results["region_fixtures"] += 1
    for h in (1, 2, 3):
        a = zeros(2 * h + 2)
        labels = list(range(2 * h)) + [2 * h, 2 * h]
        for j in range(h):
            skew_pair(a, 2 * j, 2 * j + 1, F(j + 1, 7))
        skew_pair(a, 2 * h, 2 * h + 1, F(3, 5))
        p = cross_polynomial(a, labels)
        expected = F(factorial(h), 7 ** h) * F(3, 5)
        check("sharp_orders", len(p) == h + 1 and p[h] == q(expected)
              and all(not x for x in p[:h]),
              "exact h onset with a nonzero same-region contact")
        results["sharp_h"].append({"h": h, "coefficient": str(expected)})
    return results


def independent_histories():
    group = "signed_ratio_and_independent_histories"
    weight = [F(1), F(2), F(3)]
    reference = [F(5), F(7), F(11)]
    damping = [F(1, 2), F(2, 3), F(3, 4)]
    vacuum = [F(-1), F(2), F(4)]
    a, b = [F(1), F(-2), F(3)], [F(-2), F(1), F(4)]
    zstar = sum(w * p for w, p in zip(weight, reference))
    zdamped = sum(w * p * d for w, p, d in zip(weight, reference, damping))
    zsigned = sum(w * p for w, p in zip(weight, vacuum))
    check(group, zsigned > 0 and any(x < 0 for x in vacuum), "signed fixture retained")
    for sources in (a, b):
        check(group, all(abs(x) <= p * d for x, p, d in zip(sources, reference, damping)),
              "pointwise damped envelope")
        numerator = sum(w * abs(x) for w, x in zip(weight, sources))
        check(group, numerator / zstar <= zdamped / zstar, "integrated reference bound")
        check(group, numerator / zsigned == (zstar / zsigned) * (numerator / zstar),
              "exact physical conversion without deleting ratio")
    double_absolute = sum(weight[i] * weight[j] * abs(a[i] * b[j])
                          for i in range(3) for j in range(3))
    check(group, double_absolute == sum(w * abs(x) for w, x in zip(weight, a))
          * sum(w * abs(x) for w, x in zip(weight, b)), "two independent absolute histories")
    check(group, double_absolute / zsigned ** 2 <= (zdamped / zsigned) ** 2,
          "two copies retain the squared damped-to-signed ratio")
    independent_signed = sum(weight[i] * weight[j] * a[i] * b[j]
                             for i in range(3) for j in range(3)) / zsigned ** 2
    coalesced = sum(w * x * y for w, x, y in zip(weight, a, b)) / zsigned
    check(group, independent_signed != coalesced,
          "same-history substitution fails and is not used")
    return {"reference_partition": str(zstar), "damped_partition": str(zdamped),
            "signed_partition": str(zsigned), "two_history_absolute": str(double_absolute),
            "independent_signed": str(independent_signed), "coalesced_control": str(coalesced)}


def source_audit(cache):
    manifest_path = Path(__file__).with_name("multiregion_all_field_source_manifest.json")
    manifest = json.loads(manifest_path.read_text())
    audited = []
    if cache is None:
        return {"status": "not_requested", "count": 0, "sources": []}
    for source in manifest["sources"]:
        path = Path(cache) / source["commit"] / source["path"]
        data = path.read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        check("source_git_blob_hashes", actual == source["git_blob_sha"], source["path"])
        audited.append({"path": source["path"], "git_blob_sha": actual})
    return {"status": "exact_cache_verified", "count": len(audited), "sources": audited}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    constants()
    results = {"arithmetic": "exact rational real and imaginary parts; no floats",
               "scope": "finite identity checks; analytic theorem proved in the note; no Haar or Lean claim",
               "gaussian_borders": gaussian_borders(), "regions": region_checks(),
               "two_histories": independent_histories(), "sources": source_audit(args.source_cache)}
    results["checks_by_group"] = CHECKS
    results["total_checks"] = sum(CHECKS.values())
    results["score_change_requested"] = False
    folder = Path(__file__).resolve().parent
    results["artifacts_sha256"] = {name: hashlib.sha256((folder / name).read_bytes()).hexdigest()
                                   for name in ("multiregion_all_field_locality.md",
                                                "verify_multiregion_all_field.py",
                                                "multiregion_all_field_source_manifest.json")}
    print(json.dumps(results, indent=2) if args.json else
          f"PASS: {results['total_checks']} exact checks; "
          f"{results['gaussian_borders']['endpoint_borders']} native borders; "
          f"{results['sources']['count']} source blobs.")


if __name__ == "__main__":
    main()
