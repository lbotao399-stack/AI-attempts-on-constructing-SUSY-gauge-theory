#!/usr/bin/env python3
"""Exact bounded checks for the complete reference mass-window estimate.

The all-period theorem is proved in the accompanying text. These checks
certify the finite identities and source bytes listed in the receipt;
they do not certify an interacting B08 trajectory.
"""
from pathlib import Path
from itertools import product
import argparse
import hashlib
import json
import sympy as s

ROOT = Path(__file__).resolve().parent
COUNT = 0


def checked(statement):
    global COUNT
    assert statement
    COUNT += 1


def zero(expression):
    checked(s.cancel(s.expand(expression)) == 0)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run():
    records = json.loads((ROOT / "source_registry.json").read_text())
    for record in records:
        data = (ROOT / record["file"]).read_bytes()
        checked(len(data) == record["bytes"])
        checked(hashlib.sha256(data).hexdigest() == record["sha256"])
        checked(hashlib.sha1(b"blob " + str(len(data)).encode()
                            + b"\0" + data).hexdigest() == record["git_blob"])

    # Exact complete Wilson dispersion identities.
    mass, v1, v2, v3 = s.symbols("mass v1 v2 v3", real=True)
    vv = (v1, v2, v3)
    w = sum(vv)
    spatial_sine_squared = sum(v * (2 - v) for v in vv)
    b = 1 + mass + w
    cosh_f = (b**2 + 1 + spatial_sine_squared) / (2 * b)
    cosh_zero = ((1 + mass) + 1 / (1 + mass)) / 2
    scalar = b - cosh_f
    zero(cosh_f**2 - 1 - scalar**2 - spatial_sine_squared)
    zero(2 * b * (cosh_f - cosh_zero)
         - (2 + (1 + mass) - 1 / (1 + mass)) * w
         - 2 * (v1 * v2 + v1 * v3 + v2 * v3))
    zero(spatial_sine_squared + w**2 - 2 * w
         - 2 * (v1 * v2 + v1 * v3 + v2 * v3))
    zero(cosh_f**2 - 1
         - (((mass + w)**2 + spatial_sine_squared)
            * ((b + 1)**2 + spatial_sine_squared)) / (4 * b**2))

    # Full electric and magnetic pole-curl norm, not one selected plane.
    half_cos_squared = [(2 - v) / 2 for v in vv]
    sine_squared = [v * (2 - v) for v in vv]
    sinh_b_squared = w * (w + 2)
    electric_norm = (sum(half_cos_squared) * sinh_b_squared
                     + (1 + w / 2) * spatial_sine_squared)
    magnetic_norm = sum(half_cos_squared[j] * sine_squared[i]
                        + half_cos_squared[i] * sine_squared[j]
                        for i in range(3) for j in range(i + 1, 3))
    zero(electric_norm - ((3 - w / 2) * sinh_b_squared
                         + (1 + w / 2) * spatial_sine_squared))
    zero(magnetic_norm - sum(sine_squared[i]
                             * sum(half_cos_squared[j]
                                   for j in range(3) if j != i)
                             for i in range(3)))
    samples = 0
    for values in product([s.Rational(0), s.Rational(1, 4),
                           s.Rational(1), s.Rational(2)], repeat=3):
        spatial_sub = dict(zip(vv, values))
        eb = electric_norm.subs(spatial_sub)
        mb = magnetic_norm.subs(spatial_sub)
        sb2 = sinh_b_squared.subs(spatial_sub)
        ww = w.subs(spatial_sub)
        checked(eb <= 4 * sb2)
        checked(mb <= 4 * ww)
        checked(eb + mb <= 6 * sb2)
        for mm in [s.Rational(-1, 2592), s.Rational(-1, 5184),
                   s.Rational(0), s.Rational(1, 5184),
                   s.Rational(1, 2592)]:
            sub = spatial_sub | {mass: mm}
            ff = cosh_f.subs(sub)
            checked(ff >= cosh_zero.subs({mass: mm}))
            checked(ff < 8)
            checked(ff**2 - 1 <= 81 * (2 * mm**2 + 14 * ww))
            checked(((b + 1)**2 + spatial_sine_squared).subs(sub) < 81)
            samples += 1

    # Every original four-spinor matrix is kept; all plane/current matrices
    # used in the trace estimate are unitary in the full dimension four.
    ii = s.I
    identity2 = s.eye(2)
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -ii], [ii, 0]]),
             s.diag(1, -1)]
    gamma = [s.kronecker_product(pauli[0], identity2)]
    gamma += [s.kronecker_product(pauli[1], p) for p in pauli]
    identity4 = s.eye(4)
    for i in range(4):
        checked(gamma[i].H == gamma[i])
        for j in range(4):
            checked(gamma[i] * gamma[j] + gamma[j] * gamma[i]
                    == 2 * int(i == j) * identity4)
    planes = [gamma[i] * gamma[j]
              for i in range(4) for j in range(i + 1, 4)]
    for matrix in planes + [p * gamma[0] for p in planes] + gamma[1:]:
        checked(matrix.H * matrix == identity4)
    for trace_matrix in [identity4, gamma[0]]:
        for sink in planes + [p * gamma[0] for p in planes] + gamma[1:]:
            for probe in planes:
                checked((trace_matrix * sink).H
                        * (trace_matrix * sink) == identity4)
                checked(probe.H * probe == identity4)

    # Both images for both kernels and their central difference multiplier.
    image_cases = 0
    for period in [9, 12, 15, 18]:
        time = period // 3
        checked(time - 1 >= 2 and time + 1 <= period - 2)
        for qb in [s.Rational(3, 2), s.Rational(2), s.Rational(4)]:
            for qf in [s.Rational(1), s.Rational(4, 3), s.Rational(3)]:
                for sb, sf in product([-1, 1], repeat=2):
                    def entry(t):
                        return (qb**(-t if sb == 1 else -(period - t))
                                * qf**(-t if sf == 1 else -(period - t)))
                    ratio = qb**(-sb) * qf**(-sf)
                    derivative = (entry(time + 1) - entry(time - 1)) / 2
                    zero(derivative - entry(time) * (ratio - 1 / ratio) / 2)
                    checked(abs((ratio - 1 / ratio) / 2)
                            <= (qb * qf - 1 / (qb * qf)) / 2)
                    checked(entry(time) <= (qb * qf)**(-time))
                    image_cases += 1

    # Geometric shell sums, independently differentiated from the generating
    # function. The finite lattice counts enumerate all integer vectors.
    x = s.symbols("x")
    series = x / (1 - x)
    moments = []
    for degree in range(1, 5):
        series = s.factor(x * s.diff(series, x))
        moments.append(series.subs(x, s.Rational(2, 3)))
    checked(moments == [6, 30, 222, 2190])
    for radius in range(1, 9):
        actual = sum(max(abs(a), abs(b), abs(c)) == radius
                     for a, b, c in product(range(-radius, radius + 1), repeat=3))
        checked(actual == 24 * radius**2 + 2)
    checked(48 * moments[2] + 4 * moments[0] == 10680)
    checked(96 * moments[3] + 8 * moments[1] == 210480)
    checked(1 + s.Rational(2, 3) > s.Rational(3, 2))
    checked(1 + 2 > 2)

    # Exact coefficients and outward constant arithmetic.
    checked(144 * 36 * 3 == 15552)
    checked(8 + 7 * 27 == 197)
    checked(7 * 27 == 189)
    checked(197 <= 200 and 189 <= 200)
    checked(15552 * 4 * 10680 == 664381440)
    checked(15552 * 200 * 16 * 210480 == 10474831872000)
    checked(15552 * 200 * 4 * 10680 == 132876288000)
    checked(2 * (36 + 664381440 * 4) == 5315051592)
    checked(5315051592 < 6 * 10**9)
    checked(2 * 10474831872000 * 16 == 335194619904000)
    checked(2 * (72 + 132876288000 * 4) == 1063010304144)
    checked(335194619904000 < 4 * 10**14)
    checked(1063010304144 < 4 * 10**14)
    checked(2 * (6 * 10**9) * (4 * 10**14) < 5 * 10**24)
    checked(s.Rational(2592, 2591) < 2)

    return {
        "status": "PASS",
        "scope": "Complete compact weak-coupling reference only; B08 open, Wilson score 40.",
        "exact_checks": COUNT,
        "wilson_dispersion_fixtures": samples,
        "complete_thermal_image_cases": image_cases,
        "complete_clifford_dimension": 4,
        "complete_clover_planes": 6,
        "integer_shell_moments": [int(v) for v in moments],
        "spatial_shell_budgets": [10680, 210480],
        "source_blobs": len(records),
        "sha256": {
            "proof": digest(ROOT / "reference_signal_mass_window.md"),
            "verifier": digest(Path(__file__)),
            "source_registry": digest(ROOT / "source_registry.json"),
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = run()
    certificate = ROOT / "reference_signal_mass_window_certificate.json"
    if args.check:
        checked(json.loads(certificate.read_text()) == result)
    else:
        certificate.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))
