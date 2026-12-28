#!/usr/bin/env python3
"""Exact CPU checks for P06. No floating arithmetic, GPU, or gauge sampling.

The analytic statements are in proof.md. Finite auxiliary matrices check only
their stated algebra. The 24-generator fixture is a fixed-background Wilson
identity; the scalar convolution contact uses the actual SU(2) Wilson kernel.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

BASE = "e071c72aa4c73ff5faa50a160e38365ca1f70cc9"
PR244 = "d5487df77d2434604d7d8a68dbdada8283f0f48d"
FROZEN = "b1ad828db63243a62941cc7416fe970710ffc654"
HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / ".git").exists())
MAIN_INPUTS = [
    "AGENTS.md", "COORDINATION.md", "CONTRIBUTING.md", "n1/AGENTS.md",
    "n1/research/stage25_20261124/source_transfer_theorem.md",
    "n1/research/continuum_20261124/verify_all_slabs.py",
    "n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md",
    "n1/research/intrinsic_covariance_20261125/local_mass_sources.md",
    "n1/research/team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/spatial_kernel_sources.md",
    "n1/research/stage30_20261124/wilson/ward/current_and_ward.md",
    "n1/research/stage45_wilson_signed_magnetic_20261128/signed_two_slice_polynomial_marks.md",
    "n1/research/stage45_wilson_signed_magnetic_20261128/signed_closed_flux_capping.md",
    "n1/research/stage45_wilson_signed_magnetic_20261128/signed_electric_exponential_mark.md",
    "n1/research/stage45_wilson_signed_magnetic_20261128/signed_uncut_electric_source_words.md",
    "n1/research/shaoyang-verified-evidence-20261126/C14/c14_original_temporal_plaquette_kinetic_mark.md",
]


def mat(rows):
    return [[F(x) for x in r] for r in rows]


def zeros(n, m=None):
    return [[F(0) for _ in range(n if m is None else m)] for _ in range(n)]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def trans(a):
    return [list(r) for r in zip(*a)]


def mm(a, b):
    bt = trans(b)
    return [[sum(x*y for x, y in zip(r, c)) for c in bt] for r in a]


def add(a, b):
    return [[x+y for x, y in zip(r, s)] for r, s in zip(a, b)]


def sub(a, b):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(a, z):
    return [[z*x for x in r] for r in a]


def kron(a, b):
    return [[x*y for x in ar for y in br] for ar in a for br in b]


def power(a, n):
    out = eye(len(a))
    while n:
        if n & 1:
            out = mm(out, a)
        a = mm(a, a)
        n //= 2
    return out


def chain(*items):
    out = items[0]
    for a in items[1:]:
        out = mm(out, a)
    return out


def determinant(a):
    a = [r[:] for r in a]
    z = F(1)
    for k in range(len(a)):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return F(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            z = -z
        z *= a[k][k]
        for i in range(k+1, len(a)):
            f = a[i][k] / a[k][k]
            for j in range(k+1, len(a)):
                a[i][j] -= f*a[k][j]
    return z


def inverse(a):
    n = len(a)
    a = [r[:] + e for r, e in zip(a, eye(n))]
    for k in range(n):
        pivot = next(i for i in range(k, n) if a[i][k])
        a[k], a[pivot] = a[pivot], a[k]
        d = a[k][k]
        a[k] = [x/d for x in a[k]]
        for i in range(n):
            if i != k:
                f = a[i][k]
                a[i] = [x-f*y for x, y in zip(a[i], a[k])]
    return [r[n:] for r in a]


def pfaffian(a):
    """First-pair elimination, independent of imported last-pair code."""
    assert a == scale(trans(a), -1)
    a = [r[:] for r in a]
    n = len(a)
    z = F(1)
    for k in range(0, n, 2):
        pivot = next((j for j in range(k+1, n) if a[k][j]), None)
        if pivot is None:
            return F(0)
        if pivot != k+1:
            a[k+1], a[pivot] = a[pivot], a[k+1]
            for r in a:
                r[k+1], r[pivot] = r[pivot], r[k+1]
            z = -z
        d = a[k][k+1]
        z *= d
        for i in range(k+2, n):
            for j in range(i+1, n):
                a[i][j] += (a[k+1][i]*a[k][j]
                            - a[k][i]*a[k+1][j]) / d
                a[j][i] = -a[i][j]
    return z


def original_wilson_two_times(b0, b1, boundary):
    """One spatial site, all spatial links I, canonical C and gamma_0.

    Nt=2 means the interior hopping and thermal seam both join these sites.
    Both are inserted. boundary=-1 is AP, +1 is periodic.
    """
    eps = mat([[0, 1], [-1, 0]])
    c4 = [[F(0) for _ in range(4)] for _ in range(4)]
    for i in range(2):
        for j in range(2):
            c4[i][j+2] = eps[i][j]
            c4[i+2][j] = eps[i][j]
    charge = kron(c4, eye(3))
    g = [1]*6 + [-1]*6
    d = zeros(24)
    for i in range(12):
        d[i][i] = b0
        d[12+i][12+i] = b1
        d[i][12+i] = -F(1-g[i], 2) - boundary*F(1+g[i], 2)
        d[12+i][i] = -F(1+g[i], 2) - boundary*F(1-g[i], 2)
    out = mm(kron(eye(2), charge), d)
    assert out == scale(trans(out), -1)
    return out


def two_time_pfaffian_check():
    vand = [[F(i)**k for k in range(7)] for i in range(7)]
    vi = inverse(vand)
    coeffs = {}
    for bc in (-1, 1):
        values = [[pfaffian(original_wilson_two_times(F(1+i), F(1+j), bc))
                   for j in range(7)] for i in range(7)]
        coef = mm(mm(vi, values), trans(vi))
        coeffs[bc] = coef
        # Independent complete 64-state trace, including periodic parity.
        for p in range(7):
            for q in range(7):
                expected = sum(F(comb(6, h)*comb(h, p)*comb(h, q)
                                 * ((-bc)**(6-h)))
                               for h in range(max(p, q), 7))
                assert coef[p][q] == expected, (bc, p, q)
    ap = coeffs[-1]
    assert ap[0][0] == 64
    assert coeffs[1][0][0] == 0
    bilocal = [F(factorial(k))*ap[k][k]/64 for k in range(7)] + [F(0)]
    expected = [F(1), F(21, 2), F(195, 4), F(945, 8),
                F(585, 4), F(315, 4), F(45, 4), F(0)]
    assert bilocal == expected
    fake = [sum(F(comb(6, h)*h**(2*k), 64*factorial(k))
                for h in range(7)) for k in range(8)]
    assert fake[2] == 84 != bilocal[2]
    assert fake[7] == F(354487187, 960) != bilocal[7]
    # The periodic zero-vacuum control is never normalized by its Pfaffian.
    saturated = factorial(6)*coeffs[1][6][6]
    assert saturated == 720
    return {
        "scope": "Exact fixed-background original Wilson algebra, not a gauge integral.",
        "majorana_dimension": 24, "coherent_modes_each_slice": 6,
        "pfaffian_grid_evaluations": 98, "complete_mass_coefficients_checked": 98,
        "AP_coefficients_checked": 49, "AP_vacuum": "64",
        "bilocal_coefficients_k0_to_k7": list(map(str, bilocal)),
        "naive_mapped_power_degree_2": str(fake[2]),
        "naive_mapped_power_degree_7": str(fake[7]),
        "periodic_boundary_control": {
            "vacuum": "0", "unnormalized_bilocal_saturation": str(saturated),
            "scope": "Boundary/saturation negative control outside AP theorem."
        },
    }, ap, bilocal


def ordered_word_check():
    t = mat([[2, 1], [1, 1]])
    q = mat([[1, 0], [0, -1]])
    r = mat([[0, 1], [1, 0]])
    ps = [mat([[1, 0], [0, 0]]), mat([[0, 0], [0, 1]])]
    gap_list = [(1, 2, 1, 1), (2, 1, 1, 2), (1, 1, 3, 1), (2, 3, 2, 1)]
    expected = [F(10, 41), F(41, 161), F(87, 322), F(521, 2207)]
    vals = []
    for gaps, wanted in zip(gap_list, expected):
        a, b, c, d = gaps
        z = tr(power(t, sum(gaps)))
        n = sum(tr(chain(p, power(t, a), q, power(t, b),
                         p, power(t, c), r, power(t, d))) for p in ps)
        assert n/z == wanted and abs(n/z) <= 1
        vals.append(str(n/z))
    z = tr(power(t, 5))
    wrong = sum(tr(chain(p, q, power(t, 3), p, t, r, t)) for p in ps)/z
    assert wrong == F(14, 41) != expected[0]
    return {"scope": "Auxiliary noncommuting positive-transfer identities.",
            "gaps": gap_list, "ordered_ratios": vals,
            "wrong_time_order_ratio": str(wrong)}


def feature_controls():
    a = [mat([[1, 0], [0, 0]]), mat([[0, 0], [1, 0]])]
    b = [trans(x) for x in a]
    row = add(mm(a[0], trans(a[0])), mm(a[1], trans(a[1])))
    col = add(mm(trans(a[0]), a[0]), mm(trans(a[1]), a[1]))
    assert row == eye(2) and col == mat([[2, 0], [0, 0]])
    t = mat([[2, 0], [0, 1]])
    value = sum(tr(chain(x, t, y, t)) for x, y in zip(a, b))/tr(power(t, 2))
    assert value == F(6, 5) > 1
    t = mat([[1, F(-1, 10), F(3, 5)],
             [F(-1, 10), 1, F(3, 5)], [F(3, 5), F(3, 5), 1]])
    c = mat([[1, -1, 1], [-1, 1, 1], [1, 1, 1]])
    minors = [determinant([row[:k] for row in t[:k]]) for k in (1, 2, 3)]
    assert minors == [F(1), F(99, 100), F(99, 500)]
    assert determinant(c) == -4
    t2 = power(t, 2)
    num = sum(c[i][j]*t[i][j]*t2[j][i] for i in range(3) for j in range(3))
    ratio = num/tr(power(t, 3))
    assert ratio == F(1807, 1791) > 1
    return {
        "scope": "Auxiliary countercontrols; no Wilson-state realization claimed.",
        "missing_opposite_row_column_ratio": str(value),
        "pointwise_kernel_sup": "1", "pointwise_only_ratio": str(ratio),
        "positive_transfer_principal_minors": list(map(str, minors)),
        "kernel_determinant": "-4",
    }


def kernel_rank_six_check():
    rz = mat([[0, -1, 0], [1, 0, 0], [0, 0, 1]])
    o = kron(eye(2), rz)
    l = [r1+r2 for r1, r2 in zip(scale(eye(6), F(3, 5)), scale(o, F(4, 5)))]
    assert mm(l, trans(l)) == eye(6)
    delta = mm(trans(l), l)
    b = kron(mat([[2, F(-1, 2)], [F(-1, 2), 3]]), eye(6))
    bm = sub(b, eye(12))
    assert all(determinant([row[:k] for row in bm[:k]]) > 0 for k in range(1, 13))
    assert mm(delta, b) != mm(b, delta)
    h = chain(l, inverse(b), trans(l))
    diagonal = [F(236, 575), F(236, 575), F(284, 575)]*2
    assert h == [[diagonal[i] if i == j else F(0) for j in range(6)] for i in range(6)]
    e = []
    for k in range(7):
        val = sum(determinant([[h[i][j] for j in inds] for i in inds])
                  for inds in combinations(range(6), k))
        assert 0 <= val <= comb(6, k)
        e.append(val)
    assert e[6] == F(250198494416896, 36141574462890625) > 0
    return {"scope": "Auxiliary noncommuting row/kernel algebra; not a gauge ensemble.",
            "source_rank": 6, "ambient_coherent_dimension": 12,
            "LL_transpose": "I_6", "kernel_commutes_with_B": False,
            "Gram_eigenvalues": list(map(str, diagonal)),
            "all_elementary_coefficients": list(map(str, e)),
            "saturated_coefficient": str(e[6])}


def g(q, u):
    return sum(F(factorial(k)*comb(q, k)**2)*u**k for k in range(q+1))


def radius_check():
    co = [factorial(k)*comb(6, k)**2 for k in range(7)]
    assert co == [1, 36, 450, 2400, 5400, 4320, 720]
    vals = {n: g(6, F(1, n)) for n in (46, 47, 64, 72)}
    assert vals[47] == F(21492799591, 10779215329) < 2
    assert vals[46] == F(1196815717, 592143556) > 2
    assert vals[72] == F(1541586389, 967458816) < F(8, 5)
    assert 1/(2-vals[72]) < F(5, 2)
    assert vals[72]/(2-vals[72]) < 4
    return {"coefficients": co,
            "values": {str(k): str(v) for k, v in vals.items()},
            "edge_disk_margin": str(2-vals[47]),
            "clean_disk_margin": str(2-vals[72]),
            "clean_inverse_bound": "5/2", "clean_normalized_word_bound": "4 B"}


def quotient_check(ap, f):
    # W=M_0, with ALL original endpoint contacts before mapping.
    numerator = [F(factorial(k+1))*ap[k+1][k]/64 for k in range(6)] + [F(0)]
    nmax = 18
    inv = [F(1)]
    for n in range(1, nmax+1):
        inv.append(-sum(f[j]*inv[n-j] for j in range(1, min(n, 6)+1)))
    out = [sum(numerator[j]*inv[n-j] for j in range(min(n, 6)+1))
           for n in range(nmax+1)]
    for n in range(nmax+1):
        reconstructed = sum(f[j]*out[n-j] for j in range(min(n, 6)+1))
        assert reconstructed == (numerator[n] if n < len(numerator) else 0)
    assert numerator[0] == 3 and numerator[1] == 30 and out[1] == F(-3, 2)
    assert out[7] != 0
    r = F(1, 72)
    partial_norm = sum(abs(x)*r**i for i, x in enumerate(out))
    assert partial_norm < 4*12  # literal complete Majorana budget b(M)=12 at m=0
    return {"scope": "Exact quotient coefficients, not an infinite-series proof.",
            "degrees_checked": nmax+1, "raw_first_response": str(numerator[1]),
            "normalized_first_response": str(out[1]),
            "nonzero_degree_7_response": str(out[7]),
            "quotient_coefficients": list(map(str, out)),
            "radius": str(r), "partial_absolute_norm": str(partial_norm),
            "literal_spectator_budget": 12}


def series_interval(d, count=16):
    z = F(4)  # beta=4, so beta^2/4=4
    lower = sum(z**k/F(factorial(k)*factorial(k+d)) for k in range(count+1))
    first = z**(count+1)/F(factorial(count+1)*factorial(count+1+d))
    ratio = z/F((count+2)*(count+2+d))
    assert 0 < ratio < 1
    return lower, lower+first/(1-ratio)


def wilson_contact_check():
    a = series_interval(1)
    s2 = series_interval(2)
    s3 = series_interval(3)
    ap = (2*s2[0], 2*s2[1])
    app = (s2[0]/2+4*s3[0], s2[1]/2+4*s3[1])
    low = app[0]/a[1]-(ap[1]/a[0])**2
    high = app[1]/a[0]-(ap[0]/a[1])**2
    assert F(1, 16) < low < high
    return {"scope": "Actual SU(2) Wilson one-link convolution contact, not full gauge-state sampling.",
            "beta": 4, "series_terms_each": 17,
            "variance_lower": str(low), "variance_upper": str(high),
            "certified_variance_greater_than": "1/16",
            "meaning": "H_(tau^2) is not (H_tau)^2 on the trivial irrep."}


def envelope_scaling_check():
    checks = 0
    for q in (6, 48, 384, 3072):
        for k in range(32):
            v = F(1)
            for r in range(k):
                v *= F(q-r, q)**2 if r < q else 0
            assert 0 <= 1-v <= F(k*(k-1), q)
            checks += 1
    rows = []
    for n in (2, 4, 8, 16):
        q = 6*n**3
        a = F(1, n)
        rho = F(1, 4*q*q)  # e^(1/4)<2, by its positive geometric majorant
        assert rho/a**6 == F(1, 144)
        rows.append({"N": n, "a": str(a), "q": q, "first_coefficient": q*q,
                     "local_safe_radius": str(rho),
                     "local_radius_divided_by_a6": str(rho/a**6),
                     "rank_six_smear_s": "1", "rank_six_clean_radius": "1/72"})
    # Rational certificate used in the sharpened root bracket q>=6:
    assert (F(7, 10)+F(1, 6))**2*(1+F(1, 6)) == F(1183, 1350) < 1
    return {"scope": "Finite coefficient checks; all-q asymptotic proved in the note.",
            "falling_factorial_deficit_checks": checks, "physical_scaling_rows": rows,
            "root_error_certificate": "1183/1350 < 1"}


def source_hashes():
    refs = [(BASE, p) for p in MAIN_INPUTS]
    refs += [(PR244, "n1/research/cliff40_20261126/19/proof.md"),
             (FROZEN, "n1/milestones/ledger.json")]
    out = []
    for sha, path in refs:
        resolved = subprocess.check_output(["git", "rev-parse", sha], cwd=ROOT, text=True).strip()
        assert resolved == sha
        data = subprocess.check_output(["git", "show", sha+":"+path], cwd=ROOT)
        blob = subprocess.check_output(["git", "rev-parse", sha+":"+path],
                                       cwd=ROOT, text=True).strip()
        out.append({"commit": sha, "path": path, "git_blob": blob,
                    "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)})
    return out


def run():
    fixture, ap, coefficients = two_time_pfaffian_check()
    result = {
        "task": "SUSY Pro P06 / cliff40-19 / C14",
        "base": BASE, "PR244_input": PR244, "frozen_rubric": FROZEN,
        "arithmetic": "Python standard-library Fraction; no floating arithmetic.",
        "environment": {"python": sys.version.split()[0], "gpu": False},
        "two_time_original_pfaffian": fixture,
        "ordered_extra_time_words": ordered_word_check(),
        "feature_negative_controls": feature_controls(),
        "noncommuting_rank_six_kernel": kernel_rank_six_check(),
        "sharp_source_radius": radius_check(),
        "source_dependent_quotient": quotient_check(ap, coefficients),
        "actual_wilson_kernel_contact": wilson_contact_check(),
        "cutoff_envelope": envelope_scaling_check(),
        "source_hashes": source_hashes(),
        "passed": True,
        "limitations": [
            "Finite checks do not prove the analytic gauge integral bound or cutoff uniformity.",
            "No GPU, gauge sampling, continuum extrapolation, tuned trajectory or Lean build.",
            "The periodic fixture is a boundary negative control, not the theorem's measure.",
            "The full source class remains smaller than frozen C14."
        ],
    }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = run()
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write_receipt:
        (HERE / "receipt.json").write_text(payload)
    print(payload, end="")
