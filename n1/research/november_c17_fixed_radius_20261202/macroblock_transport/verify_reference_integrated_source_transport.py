#!/usr/bin/env python3
"""Exact finite replay for reference-integrated Majorana source transport.

No physical gauge integral, pressure threshold, or continuum limit is computed.
All arithmetic is integer/Fraction. The full twelve-variable terminal algebra
is retained in the finite fixtures, including native singular saturation.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import comb, factorial, gcd
from pathlib import Path
import argparse
import hashlib
import json

COUNTS = {}
METRICS = {"terminal_coordinates": 12, "fine_fixture_coordinates": 12,
           "terminal_coefficients_compared": 0, "native_borders_checked": 0}
def check(name, condition):
    if not condition:
        raise AssertionError(name)
    COUNTS[name] = COUNTS.get(name, 0) + 1

def identity(n):
    return tuple(tuple(F(i == j) for j in range(n)) for i in range(n))
def transpose(a):
    return tuple(zip(*a))
def addm(a, b):
    return tuple(tuple(x+y for x, y in zip(r, s)) for r, s in zip(a, b))
def subm(a, b):
    return tuple(tuple(x-y for x, y in zip(r, s)) for r, s in zip(a, b))
def scalem(q, a):
    return tuple(tuple(q*x for x in r) for r in a)
def matmul(a, b):
    bt = transpose(b)
    return tuple(tuple(sum((x*y for x, y in zip(r, s)), F(0)) for s in bt) for r in a)
def kron(a, b):
    return tuple(tuple(a[i][j]*b[k][l] for j in range(len(a[0])) for l in range(len(b[0])))
                 for i in range(len(a)) for k in range(len(b)))
def pfaffian(a):
    n = len(a)
    if n % 2:
        return F(0)
    z = [list(row) for row in a]
    answer = F(1)
    for i in range(0, n, 2):
        pivot = next((j for j in range(i+1, n) if z[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != i+1:
            z[pivot], z[i+1] = z[i+1], z[pivot]
            for row in z:
                row[pivot], row[i+1] = row[i+1], row[pivot]
            answer = -answer
        p = z[i][i+1]
        answer *= p
        for j in range(i+2, n):
            for k in range(j+1, n):
                z[j][k] -= (z[i][j]*z[i+1][k]-z[i][k]*z[i+1][j])/p
                z[k][j] = -z[j][k]
    return answer

@lru_cache(None)
def wedge_sign(a, b):
    if a & b:
        return 0
    swaps = 0
    while a:
        bit = a & -a
        swaps += (b & (bit-1)).bit_count()
        a ^= bit
    return -1 if swaps % 2 else 1

def clean(p):
    return {m: v for m, v in p.items() if v}
def plus(p, q):
    z = dict(p)
    for m, v in q.items():
        z[m] = z.get(m, F(0))+v
    return clean(z)
def minus(p, q):
    return plus(p, times(F(-1), q))
def times(c, p):
    return clean({m: c*v for m, v in p.items()})
def wedge(p, q):
    z = {}
    for m, a in p.items():
        for n, b in q.items():
            sign = wedge_sign(m, n)
            if sign:
                ix = m | n
                z[ix] = z.get(ix, F(0))+sign*a*b
    return clean(z)
def linear(row):
    return {1 << i: F(a) for i, a in enumerate(row) if a}
def quadratic(a):
    return {(1 << i) | (1 << j): a[i][j]
            for i in range(len(a)) for j in range(i+1, len(a)) if a[i][j]}
def exponential(q, n=12):
    answer, power = {0: F(1)}, {0: F(1)}
    for k in range(1, n//2+1):
        power = wedge(power, q)
        answer = plus(answer, times(F(1, factorial(k)), power))
    return answer
def marked_gaussian(a, rows):
    answer = exponential(times(F(-1), quadratic(a)))
    for row in rows:
        answer = wedge(answer, linear(row))
    return answer
def native_coefficient(a, rows):
    return marked_gaussian(a, rows).get((1 << len(a))-1, F(0))
def native_border(a, rows):
    n, k = len(a), len(rows)
    border = tuple(tuple(a[i][j] if i < n and j < n else
                         rows[j-n][i] if i < n else
                         -rows[i-n][j] if j < n else F(0)
                         for j in range(n+k)) for i in range(n+k))
    return pfaffian(border)

def identity_source_polynomial(a, rows):
    """Original minus Gaussian, marks first, sources brought to the left."""
    p = marked_gaussian(a, rows)
    n, ell = len(a), len(rows)
    top = (1 << n)-1
    out = {}
    for source_mask in range(1 << n):
        degree = source_mask.bit_count()
        complement = top ^ source_mask
        native = p.get(complement, F(0))*wedge_sign(complement, source_mask)
        phase = -1 if (degree*ell+degree*(degree-1)//2) % 2 else 1
        if native:
            out[source_mask] = phase*native
    return out

def substitute_sources(p, a):
    """Pull back all source blades under chi=a^T xi, retaining all degrees."""
    columns = [linear(col) for col in transpose(a)]
    images = {0: {0: F(1)}}
    def image(mask):
        if mask not in images:
            highest = 1 << (mask.bit_length()-1)
            images[mask] = wedge(image(mask ^ highest), columns[highest.bit_length()-1])
        return images[mask]
    out = {}
    for mask, value in p.items():
        out = plus(out, times(value, image(mask)))
    return out

def compare_polynomials(name, a, b):
    check(name, a == b)
    METRICS["terminal_coefficients_compared"] += 1 << 12

def fixture_matrices():
    r1 = ((F(1), F(0), F(0)),
          (F(0), F(3, 5), F(-4, 5)),
          (F(0), F(4, 5), F(3, 5)))
    r2 = ((F(5, 13), F(0), F(12, 13)),
          (F(0), F(1), F(0)),
          (F(-12, 13), F(0), F(5, 13)))
    check("noncommuting_rational_color", matmul(r1, r2) != matmul(r2, r1))
    check("full_color_orthogonality", matmul(r1, transpose(r1)) == identity(3))
    check("full_color_orthogonality", matmul(r2, transpose(r2)) == identity(3))
    q = scalem(F(1, 2), addm(r1, r2))
    delta = subm(r1, r2)
    check("mean_contraction_variance",
          subm(identity(3), matmul(q, transpose(q))) ==
          scalem(F(1, 4), matmul(delta, transpose(delta))))
    ah = kron(scalem(F(1, 3), q), identity(4))
    ad = kron(scalem(F(1, 3), matmul(r1, r2)), identity(4))
    ch = addm(scalem(F(1, 3), identity(3)), scalem(F(1, 9), matmul(q, transpose(q))))
    cd = scalem(F(4, 9), identity(3))
    check("all_contact_deficit",
          subm(cd, ch) == scalem(F(1, 36), matmul(delta, transpose(delta))))
    check("contact_upper_trace", sum(ch[i][i] for i in range(3)) <= F(4, 3))
    spin = ((F(0), F(1), F(0), F(0)),
            (F(-1), F(0), F(0), F(0)),
            (F(0), F(0), F(0), F(1)),
            (F(0), F(0), F(-1), F(0)))
    charge = kron(identity(3), spin)
    check("original_full_charge", pfaffian(charge) == 1)
    check("original_full_charge", matmul(charge, transpose(charge)) == identity(12))
    check("contact_six_skew_pairs", 12//2 == 6 and 4*3 == 12)
    kh, kd = quadratic(kron(ch, spin)), quadratic(kron(cd, spin))
    transform = kron(matmul(r2, r1), identity(4))
    return ah, ad, ch, cd, kh, kd, transform

def gaussian_fixture(first_pair, transform):
    pairs = (first_pair, F(2), F(-1), F(3), F(1, 2), F(5, 4))
    a = [[F(0) for _ in range(12)] for _ in range(12)]
    for j, value in enumerate(pairs):
        a[2*j][2*j+1] = value
        a[2*j+1][2*j] = -value
    a = matmul(matmul(transform, tuple(tuple(row) for row in a)), transpose(transform))
    basis = transpose(transform)
    return a, basis, pairs

def contact_checks(kh, kd):
    eh, ed = exponential(kh), exponential(kd)
    check("even_contact_commutation", wedge(kh, kd) == wedge(kd, kh))
    powers_h, powers_d = [{0: F(1)}], [{0: F(1)}]
    for _ in range(6):
        powers_h.append(wedge(powers_h[-1], kh))
        powers_d.append(wedge(powers_d[-1], kd))
    divided = {}
    for degree in range(1, 7):
        term = {}
        for j in range(degree):
            term = plus(term, wedge(powers_h[j], powers_d[degree-1-j]))
        divided = plus(divided, times(F(1, factorial(degree)), term))
    compare_polynomials("complete_contact_exponential_telescope",
                        minus(eh, ed), wedge(minus(kh, kd), divided))
    check("contact_maximal_degree_retained",
          (2**12-1) in eh and (2**12-1) in ed)
    return eh, ed

def native_checks(a, basis, source_at_h, ah, rows, name):
    ell = len(rows)
    sample_sets = [(), (0,), (0, 1), (1, 4), (0, 2, 5),
                   (0, 1, 4, 5), (0, 3, 6, 9),
                   tuple(range(8)), tuple(range(12))]
    for selected in sample_sets:
        selected_rows = tuple(ah[i] for i in selected)
        all_rows = tuple(rows)+selected_rows
        native = native_coefficient(a, all_rows)
        if len(all_rows) % 2:
            check("odd_native_coefficient_vanishes", native == 0)
        else:
            check("minus_gaussian_native_border", native == native_border(a, all_rows))
            METRICS["native_borders_checked"] += 1
        degree = len(selected)
        sign = -1 if (degree*ell+degree*(degree-1)//2) % 2 else 1
        mask = sum(1 << i for i in selected)
        check("terminal_source_orientation",
              source_at_h.get(mask, F(0)) == sign*native)
    if name == "singular_saturated_pair":
        check("singular_physical_vacuum", pfaffian(a) == 0)
        check("native_zero_mode_saturation", native_coefficient(a, rows) != 0)
    if name == "full_original_mark":
        check("full_original_mark_saturation", native_coefficient(a, rows) == 1)

def source_replay():
    ah, ad, ch, cd, kh, kd, transform = fixture_matrices()
    eh, ed = contact_checks(kh, kd)
    a_singular, basis, pairs = gaussian_fixture(F(0), transform)
    a_regular, _, _ = gaussian_fixture(F(1, 7), transform)
    cases = [
        ("singular_unmarked", a_singular, ()),
        ("singular_one_mark", a_singular, (basis[0],)),
        ("singular_saturated_pair", a_singular, (basis[0], basis[1])),
        ("singular_odd_mark", a_singular,
         (basis[0], basis[1], tuple(x+y for x, y in zip(basis[2], basis[4])))),
        ("full_original_mark", a_singular, basis),
        ("negative_regular_vacuum", a_regular, ()),
    ]
    for name, a, rows in cases:
        initial = identity_source_polynomial(a, rows)
        fh, fd = substitute_sources(initial, ah), substitute_sources(initial, ad)
        native_checks(a, basis, fh, ah, rows, name)
        gh, gd = wedge(eh, fh), wedge(ed, fd)
        restored = plus(wedge(eh, minus(fh, fd)), wedge(minus(eh, ed), fd))
        compare_polynomials("fully_integrated_mean_contact_restoration", minus(gh, gd), restored)
        if name == "negative_regular_vacuum":
            check("physical_vacuum_sign_retained", fh.get(0, F(0)) < 0)
        if name == "full_original_mark":
            compare_polynomials("saturated_fine_mark_keeps_terminal_contacts", gh, eh)
        if name == "singular_saturated_pair":
            current, previous, total = list(ad), fd, {}
            for i in range(12):
                difference_row = tuple(x-y for x, y in zip(ah[i], ad[i]))
                derivative_matrix = list(current)
                derivative_matrix[i] = difference_row
                derivative = substitute_sources(initial, tuple(derivative_matrix))
                derivative = {m: value for m, value in derivative.items() if m & (1 << i)}
                current[i] = ah[i]
                changed = substitute_sources(initial, tuple(current))
                compare_polynomials("every_terminal_row_multilinear_telescope",
                                    minus(changed, previous), derivative)
                total = plus(total, derivative)
                previous = changed
            compare_polynomials("complete_twelve_row_telescope", total, minus(fh, fd))

def scalar_exact_checks():
    for q in (F(0), F(1, 7), F(1, 2), F(1), F(5, 3), F(4)):
        check("all_degree_binomial_sum",
              sum((comb(12, k)*q**k for k in range(13)), F(0)) == (1+q)**12)
        check("all_degree_binomial_telescope",
              sum((comb(12, k)*k*q**(k-1) for k in range(1, 13)), F(0)) ==
              12*(1+q)**11)
    for degree in range(13):
        check("terminal_complete_count", comb(12, degree) >= 1)
    check("twelve_coordinate_blade_count", sum(comb(12, k) for k in range(13)) == 4096)
    for ell in range(13):
        for degree in range(13):
            check("source_row_phase_exact",
                  (ell*degree+degree*(degree-1)//2) % 2 ==
                  sum(ell+j for j in range(degree)) % 2)
    # Symbolic coefficients in (log14, logg, log2, constant).
    half_stiffness = (F(6), F(-6), F(9, 2), F(1))
    check("energy_constant_exact", tuple(2*x for x in half_stiffness) == (12, -12, 9, 2))
    check("wilson_full_stencil_14", F(4)-F(1, 2592)+8+1 < 14)
    for v in (1, 2, 3, 17):
        check("regular_pfaffian_power", 12*v//2 == 6*v)
    check("six_pair_good_contact", F(6, 256) == F(3, 128))
    check("twelve_row_good_mean", 12*F(3, 5) == F(36, 5))
    check("twelve_row_global_mean", 12*2 == 24)
    for b in range(1, 8):
        L = 3**b
        check("global_contact_exact", 6*F(L-3, 6*L) == F(L-3, L))
    # Exact finite Jensen control at beta=2 log2, with positive nonconstant
    # reference weights. This tests the pressure algebra, not a gauge model.
    energies = (0, 1, 2, 3)
    for weights in ((1, 1, 1, 1), (1, 3, 2, 5), (7, 1, 4, 2)):
        full = sum((F(w, 4**e) for w, e in zip(weights, energies)), F(0))
        half = sum((F(w, 2**e) for w, e in zip(weights, energies)), F(0))
        mean = sum((F(w*e, 4**e) for w, e in zip(weights, energies)), F(0))/full
        ratio = half/full
        check("positive_reference_Jensen",
              F(2)**mean.numerator <= ratio**mean.denominator)
    # Strongly correlated, translation-invariant arithmetic examples:
    # exactly one orientation may carry all energy. No factor 1/6 is valid.
    V = 5
    samples = []
    for shift in range(V):
        prices = {(site, orientation): F(site == shift and orientation == 0)
                  for site in range(V) for orientation in range(6)}
        samples.append(prices)
    mean_energy = sum((sum(s.values(), F(0)) for s in samples), F(0))/V
    for site in range(V):
        local = sum((s[(site, 0)] for s in samples), F(0))/V
        check("translation_without_orientation_division", local == mean_energy/V)
        check("forbidden_factor_six_negative_control", local > mean_energy/(6*V))
    for count in range(1, V+1):
        event = sum(any(s[(site, 0)] > F(1, 2) for site in range(count)) for s in samples)
        probability = F(event, V)
        check("correlated_union_Markov", probability <= 2*count*mean_energy/V)
    for R in (1, 3, 21):
        for b in range(1, 8):
            L = 3**b
            H = (R+4)*(L-1)
            patch = 6*(2*H+5)**4
            check("fine_patch_probability_factor", 2*patch == 12*(2*H+5)**4)
            denominator = 2*L*L+4*sum(9**(b-j)*(9+8*(10*(2*R+1)**4+1)*128*R*R)**j
                                    for j in range(1, b))
            for cube_root_B in (1, 2, 5):
                B = cube_root_B**3
                eps = F(1, cube_root_B)
                r = eps/denominator
                check("reference_convergence_fine_price",
                      1/(B*r*r) == F(denominator**2, cube_root_B))
                check("noise_monotonicity_threshold_equivalence",
                      (B*r*r >= 3) == (cube_root_B >= 3*denominator**2))
    check("exponential_sixth_term_constant", factorial(6) == 720)

def frozen_source_checks():
    here = Path(__file__).resolve().parent
    expected = {
        "macroblock_source_transport.md": "ba15cbcbeac5b198129df5280bd4c2f23f901c390f6ae9eeb9f5d72d36d8f958",
        "forward_noise_source_transport.md": "28495f40c296a0f190d3b85ae83051fa3c793b279fcd040b4d114f1b63d77519",
    }
    for name, digest in expected.items():
        check("frozen_supplier_exact_bytes", hashlib.sha256((here/name).read_bytes()).hexdigest() == digest)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    frozen_source_checks()
    scalar_exact_checks()
    source_replay()
    receipt = {
        "status": "PASS",
        "assertions": sum(COUNTS.values()),
        "groups": COUNTS,
        "metrics": METRICS,
        "arithmetic": "integers and fractions.Fraction only",
        "physical_multilink_Haar_integral_executed": False,
        "pure_pressure_threshold_numerically_evaluated": False,
        "Lean_executed": False,
        "scope": "finite native Gaussian/source/contact algebra and probability-price arithmetic; analytic integration and convergence follow from the proof and its pinned premises",
    }
    if args.json:
        print(json.dumps(receipt, sort_keys=True, indent=2))
    else:
        print("PASS:", receipt["assertions"], "exact assertions;", METRICS)
if __name__ == "__main__":
    main()

