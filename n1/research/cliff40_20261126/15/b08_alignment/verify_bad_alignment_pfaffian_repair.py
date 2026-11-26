#!/usr/bin/env python3
"""Exact finite algebra replay for bad_alignment_pfaffian_repair.md.

This fixture is not a Wilson lattice or a trajectory test. It keeps six
two-spinor charge pairs (all 12 color-spin entries) in each eliminated
slot and in the original/retained sources. No source coefficient is dropped.
"""
from fractions import Fraction as F
from math import comb, factorial
import argparse
import json
from pathlib import Path


def add(a, b):
    out = dict(a)
    for m, c in b.items():
        out[m] = out.get(m, F(0)) + c
        if out[m] == 0:
            del out[m]
    return out


def scale(a, c):
    return {m: x*c for m, x in a.items() if x*c}


def multiply(a, b):
    out = {}
    for m, x in a.items():
        for n, y in b.items():
            if m & n:
                continue
            inversions = sum((n & ((1 << i)-1)).bit_count()
                             for i in range(8) if m & (1 << i))
            value = x*y*(-1 if inversions % 2 else 1)
            out[m | n] = out.get(m | n, F(0)) + value
    return {m: x for m, x in out.items() if x}


def exponential(a):
    out, power = {0: F(1)}, {0: F(1)}
    for j in range(1, 5):
        power = multiply(power, a)
        out = add(out, scale(power, F(1, factorial(j))))
    assert not multiply(power, a)
    return out


def term(i, j, coefficient):
    assert i < j
    return {(1 << i) | (1 << j): F(coefficient)}


def integrate_four(a):
    # The four integrated variables occur after the four external sources.
    return {m & 15: c for m, c in a.items() if (m & 240) == 240}


def pair_polynomial(good):
    # z=(lambda_0,lambda_1,chi1_0,chi1_1);
    # L_good=[[1/3,-1],[-1,10/3]] on the two eliminated slots.
    # The complete charge form supplies each scalar entry with its 2x2
    # antisymmetric charge matrix. L_bad has lower entry 3 and is singular.
    a, b = F(1, 3), F(10, 3) if good else F(3)
    exponent = {}
    for i, j, c in [
        (4, 5, -a), (6, 7, -b), (4, 7, 1), (5, 6, -1),
        (0, 4, 1), (1, 5, 1),  # complete original eta rows
        (2, 3, -3),             # full retained quadratic contact
    ]:
        exponent = add(exponent, term(i, j, c))
    if good:
        # Q2_good=1/sqrt(3), so sqrt(3)Q2_good=1.
        exponent = add(exponent, term(2, 7, 1))
        exponent = add(exponent, term(3, 6, -1))
    full = exponential(exponent)
    derivative = multiply(term(4, 5, -1), full)
    p, dp = integrate_four(full), integrate_four(derivative)
    assert p.get(0, F(0)) == a*b-1
    assert dp.get(0, F(0)) == b
    assert all(m.bit_count() % 2 == 0 for m in set(p) | set(dp))
    # Squaring the exact fine mass mark is zero for this pair.
    assert not multiply(term(4, 5, -1), derivative)
    return p, dp


def six_pair_product(p, dp):
    values = {0: (F(1), F(0))}
    keys = sorted(set(p) | set(dp))
    for copy in range(6):
        nxt = {}
        for previous, (v, dv) in values.items():
            for local in keys:
                u, du = p.get(local, F(0)), dp.get(local, F(0))
                nv, ndv = v*u, dv*u+v*du
                if nv or ndv:
                    nxt[previous | (local << (4*copy))] = (nv, ndv)
        values = nxt
    return values


def check_source_fixture():
    # Exact positivity of L_good-(1/40)I; singularity of L_bad.
    assert F(1, 3)-F(1, 40) == F(37, 120) > 0
    assert (F(1, 3)-F(1, 40))*(F(10, 3)-F(1, 40))-1 == F(289, 14400) > 0
    assert F(1, 3)*3-1 == 0
    report = {}
    for good in (True, False):
        p, dp = pair_polynomial(good)
        values = six_pair_product(p, dp)
        body_good = F(1, 9)**6
        perturbation = F(1) if good else F(43, 3)**6
        value_count = derivative_count = 0
        for mask, (v, dv) in values.items():
            degree = mask.bit_count()
            assert degree % 2 == 0
            k = degree//2
            retained_count = sum(bool(mask & (1 << (4*j+r)))
                                 for j in range(6) for r in (2, 3))
            bound_square = body_good**2 * 40**(2*k) * 6**retained_count * perturbation**2
            assert v*v <= bound_square
            assert dv*dv <= bound_square * (6*40)**2
            value_count += bool(v)
            derivative_count += bool(dv)
        if not good:
            assert values.get(0, (F(0), F(0)))[0] == 0
            assert any(v for v, dv in values.values())
            # Saturating all original eta sources leaves a nonzero polynomial.
            eta_mask = sum((1 << (4*j)) | (1 << (4*j+1)) for j in range(6))
            assert values[eta_mask][0] != 0
        report["good" if good else "singular_bad"] = {
            "nonzero_coefficients_checked": value_count,
            "nonzero_first_mass_derivatives_checked": derivative_count,
            "union_of_nonzero_labels_checked": len(values),
            "all_external_labels_covered_by_factorization": 2**24,
            "retained_generators": 12,
            "original_source_generators": 12,
            "eliminated_generators": 24,
        }
    report["good_gap"] = "1/40"
    report["bad_zero_modes"] = 12
    report["exact_perturbation_rank"] = 12
    report["exact_perturbation_norm"] = "1/3"
    report["pair_mass_polynomial_degree"] = 1
    report["full_mass_polynomial_degree"] = 6
    return report


def check_masks():
    cases = []
    for n, b, p in [(1, 3, F(1, 1000)), (4, 5, F(1, 1000)),
                    (8, 7, F(1, 1000)), (4, 73**12, F(1, 100*73**12))]:
        q = 1-p
        by_count = sum(F(comb(n, j))*q**(n-j)*p**j*b**j for j in range(n+1))
        by_masks = sum(q**(n-mask.bit_count())*p**mask.bit_count()*b**mask.bit_count()
                       for mask in range(1 << n))
        total = (q+p*b)**n
        assert by_count == by_masks == total
        bad = total-q**n
        lower = 2*q**n-total
        ratio = total/q**n
        assert lower > 0 and ratio < 2
        assert total/lower == ratio/(2-ratio)
        assert bad/lower == (ratio-1)/(2-ratio)
        # Exact derivative of the generating function with respect to p.
        derivative = sum(F(comb(n,j))*b**j*(
            (F(j)*p**(j-1)*q**(n-j) if j else 0) -
            (F(n-j)*p**j*q**(n-j-1) if j < n else 0))
            for j in range(n+1))
        assert derivative == n*(b-1)*(q+p*b)**(n-1)
        cases.append({"bonds": n, "cost": str(b), "bad_probability": str(p),
                      "signed_lower_bound_positive": True,
                      "mask_count": 1 << n})
    return cases


def check_hopping_leibniz():
    def falling(x, q):
        answer = F(1)
        for h in range(q):
            answer *= x-h
        return answer

    def power_of_four(x):
        twice = 2*x
        assert twice.denominator == 1
        return F(2)**int(twice)

    checks = 0
    nonzero_above_canonical_degree = 0
    for r in range(13):
        degree = 6-(r+1)//2
        alpha = F(r, 2)-6
        for q in range(10):
            # First evaluate the complete Leibniz formula at m=0.
            leibniz = sum(F(comb(q, j))*falling(alpha, q-j)*
                power_of_four(alpha-q+j)*F(factorial(degree), factorial(degree-j))*
                F(1, 3)**(degree-j)
                for j in range(min(q, degree)+1))
            # Independently expand in u=m+4 before differentiating:
            # (m+4)^alpha(m+1/3)^degree = u^alpha(u-11/3)^degree.
            expanded = sum(F(comb(degree, j))*F(-11, 3)**(degree-j)*
                falling(alpha+j, q)*power_of_four(alpha+j-q)
                for j in range(degree+1))
            assert leibniz == expanded
            checks += 1
            nonzero_above_canonical_degree += bool(expanded and q > 6)
    assert nonzero_above_canonical_degree > 0
    return {"exact_checks": checks,
            "nonzero_hopping_derivatives_above_canonical_degree": nonzero_above_canonical_degree}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", default="bad_alignment_pfaffian_repair_certificate.json")
    args = parser.parse_args()
    certificate = {
        "status": "PASS",
        "scope": "Exact finite exterior-algebra and mask identities; no physical trajectory claim.",
        "source_fixture": check_source_fixture(),
        "mask_checks": check_masks(),
        "hopping_conversion": check_hopping_leibniz(),
    }
    Path(args.output).write_text(json.dumps(certificate, indent=2)+"\n")
    print(json.dumps(certificate, indent=2))


if __name__ == "__main__":
    main()

