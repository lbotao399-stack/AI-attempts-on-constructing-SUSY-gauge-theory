#!/usr/bin/env python3
"""Exact identities and complete auxiliary traces; no Wilson simulation."""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parent
CHECKS = []
GAMMA0 = [1, 1, -1, -1]
REFLECTION = [(3, 1), (2, -1), (1, -1), (0, 1)]


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    CHECKS.append(name)


def rational(value):
    return str(value.numerator) + "/" + str(value.denominator)


def source_pins():
    rows = json.loads((ROOT / "source_registry.json").read_text())
    for row in rows:
        data = (ROOT / row["file"]).read_bytes()
        check("source bytes: " + row["file"], len(data) == row["bytes"])
        check("source SHA256: " + row["file"],
              hashlib.sha256(data).hexdigest() == row["sha256"])
        check("source Git blob: " + row["file"],
              hashlib.sha1(b"blob " + str(len(data)).encode()
                           + b"\0" + data).hexdigest() == row["git_blob"])
    return rows


def symbolic_identities():
    x, y, p, q = s.symbols("x y p q", nonzero=True)
    ai, aj, bi, bj = s.symbols("ai aj bi bj")

    def sh(z):
        return (z - 1/z) / 2

    def ch(z):
        return (z + 1/z) / 2

    c1, c2 = ai*sh(p)+aj*sh(q), bi*ch(p)+bj*ch(q)
    positive_product = ((bi**2-ai**2)*ch(p*p)/2
                        + (bj**2-aj**2)*ch(q*q)/2
                        + (bi**2+ai**2+bj**2+aj**2)/2
                        + (bi*bj-ai*aj)*ch(p*q)
                        + (bi*bj+ai*aj)*ch(q/p))
    check("complete polarized product identity",
          s.cancel(c2*c2-c1*c1-positive_product) == 0)

    dc1 = -ai*sh(x*x)*ch(p)-aj*sh(y*y)*ch(q)
    dc2 = -bi*sh(x*x)*sh(p)-bj*sh(y*y)*sh(q)
    wronskian = ((bi**2-ai**2)*sh(x*x)*sh(p*p)/2
                 + (bj**2-aj**2)*sh(y*y)*sh(q*q)/2
                 + (bi*bj-ai*aj)*ch(y/x)*sh(x*y)*sh(p*q)
                 + (bi*bj+ai*aj)*ch(x*y)*sh(y/x)*sh(q/p))
    check("complete polarized discrete Wronskian identity",
          s.cancel(c1*dc1-c2*dc2-wronskian) == 0)

    h, offset, z, E, N = s.symbols("h offset z E N", positive=True)
    generating = (1/(1-h*h*z)**2
                  - 1/((1-h*h*z)*(1-offset*offset*z)))
    positive_generating = ((h*h-offset*offset)*z
                           / ((1-h*h*z)**2*(1-offset*offset*z)))
    check("arbitrary-degree positive generating identity",
          s.cancel(generating-positive_generating) == 0)
    numerator = s.sinh(E)*s.sinh(h*E)*s.cosh(h*E)
    denominator = s.cosh(h*E)**2-s.cosh(offset*E)**2
    check("exact second derivative of sharpness numerator",
          s.diff(numerator, E, 2).subs(E, 0) == 2*h)
    check("exact second derivative of sharpness denominator",
          s.diff(denominator, E, 2).subs(E, 0) == 2*(h*h-offset*offset))
    check("exact even period coefficient",
          s.cancel((N/6)/(N*N/36)-6/N) == 0)
    check("exact odd period coefficient",
          s.cancel((N/6)/(N*N/36-s.Rational(1, 4))
                   - 6*N/(N*N-9)) == 0)
    return {
        "identities": [
            "complete two-energy polarization proves every product coefficient",
            "positive rational generating identity controls every scalar-series degree",
            "second derivatives give the exact sharp limiting coefficient",
        ],
        "even_coefficient": "6/N",
        "odd_coefficient": "6*N/(N*N-9)",
        "scope": "Analytic convergence and positivity are proved in the note."
    }


def transpose(matrix):
    return [list(row) for row in zip(*matrix)]


def negate(matrix):
    return [[-x for x in row] for row in matrix]


def adjoint_check(source, sign=1):
    dimension = len(source[0])
    return all(source[a][j][i] == sign*multiplier*source[b][i][j]
               for a, (b, multiplier) in enumerate(REFLECTION)
               for i in range(dimension) for j in range(dimension))


def binary_weighted_sum(terms):
    if not terms:
        return Q(0)
    largest = max(terms)
    total = sum(coefficient*(1 << (largest-exponent))
                for exponent, coefficient in terms.items())
    return Q(total)/(1 << largest)


def coefficients(left, right, gamma=False):
    dimension = len(left[0])
    return [[sum((GAMMA0[a] if gamma else 1)
                 * left[a][i][j]*right[a][i][j] for a in range(4))
             for j in range(dimension)] for i in range(dimension)]


def trace_data(exponents, N):
    dimension = len(exponents)
    partition_terms = defaultdict(int)
    for value in exponents:
        partition_terms[N*value] += 1
    partition = binary_weighted_sum(partition_terms)

    def trace(coefficient, t):
        terms = defaultdict(Q)
        for i in range(dimension):
            for j in range(dimension):
                if coefficient[i][j]:
                    exponent = (exponents[j]*(N-t-2)
                                + exponents[i]*(t-2))
                    assert exponent >= 0
                    terms[exponent] += coefficient[i][j]
        return binary_weighted_sum(terms)/(N**3*partition)

    return partition, trace


def difference(trace, coefficient, t):
    return (trace(coefficient, t+1)-trace(coefficient, t-1))/2


def dense_full_fixture():
    dimension = 64
    parity = [i.bit_count() % 2 for i in range(dimension)]

    def seed(a, b, mod, signed=False):
        return [[0 if parity[i] == parity[j] else
                 (1+(a*i+b*j) % mod)
                 * (-1 if signed and (i+j) % 3 == 0 else 1)
                 for j in range(dimension)] for i in range(dimension)]

    m0, m1 = seed(17, 13, 11), seed(13, 19, 7)
    n0, n1 = seed(11, 23, 13, True), seed(29, 7, 17, True)
    chi = [m0, m1, negate(transpose(m1)), transpose(m0)]
    supercurrent = [n0, n1, transpose(n1), negate(transpose(n0))]
    electric = [[[Q(GAMMA0[a]*chi[a][i][j]-supercurrent[a][i][j], 2)
                  for j in range(dimension)] for i in range(dimension)]
                for a in range(4)]
    check("dense fixture complete current coherent adjoint", adjoint_check(chi))
    check("dense fixture complete supercurrent coherent adjoint",
          adjoint_check(supercurrent, -1))
    check("dense fixture derived electric-current coherent adjoint",
          adjoint_check(electric, -1))
    check("dense fixture all odd transitions in every spinor source",
          all((chi[a][i][j] != 0) == (parity[i] != parity[j])
              and (supercurrent[a][i][j] != 0) == (parity[i] != parity[j])
              for a in range(4) for i in range(dimension)
              for j in range(dimension)))
    check("dense fixture all 64 states participate",
          all(any(chi[a][i][j] and supercurrent[a][i][j]
                  for a in range(4) for j in range(dimension))
              for i in range(dimension)))

    cc = [coefficients(chi, chi, gamma) for gamma in (True, False)]
    cs = [coefficients(chi, supercurrent, gamma) for gamma in (True, False)]
    ce = [coefficients(chi, electric, gamma) for gamma in (True, False)]
    ss = coefficients(supercurrent, supercurrent)
    receipts = []
    for N in (12, 15, 18, 21, 24, 27):
        t, center, r = N//3, N//2, N//6
        partition, trace = trace_data(list(range(dimension)), N)
        c1, c2 = [trace(coefficient, t) for coefficient in cc]
        d1, d2 = [difference(trace, coefficient, t) for coefficient in cc]
        center1, center2 = [trace(coefficient, center) for coefficient in cc]
        s1, s2 = [difference(trace, coefficient, t) for coefficient in cs]
        tau1, tau2 = [difference(trace, coefficient, t) for coefficient in ce]
        contrast = c2*c2-c1*c1-center2*center2+center1*center1
        W = c1*d1-c2*d2
        h, offset = Q(N, 2)-t, Q(N, 2)-center
        sharp = h/(h*h-offset*offset)
        check("full trace centered source identities N="+str(N),
              s1 == d2-2*tau1 and s2 == d1-2*tau2)
        check("full trace two thermal orientations N="+str(N),
              trace(cc[0], N-t) == -c1 and trace(cc[1], N-t) == c2)
        check("full trace exact midpoint offset N="+str(N),
              (center1 == 0) if N % 2 == 0 else (center1 != 0))
        check("full trace sharp two-time lower bound N="+str(N),
              W >= sharp*contrast > 0)
        check("full trace original-period coefficient N="+str(N),
              sharp == (Q(6, N) if N % 2 == 0 else Q(6*N, N*N-9)))
        determinant = c1*tau2-c2*tau1
        check("full trace complete Ward determinant identity N="+str(N),
              2*determinant == W-c1*s2+c2*s1)
        row = {"N": N, "t": t, "center": center, "coefficient": rational(sharp),
               "c1": rational(c1), "c2": rational(c2),
               "center_c1": rational(center1), "center_c2": rational(center2),
               "contrast": rational(contrast), "wronskian": rational(W),
               "determinant": rational(determinant)}
        if N >= 18:
            self_correlations = {u: trace(ss, u)
                                 for u in (t-r, t, t+r, t-2, t+2)}
            exact_norm = (self_correlations[t-2]-2*self_correlations[t]
                          + self_correlations[t+2])/4
            smooth_norm = (self_correlations[t-r]-2*self_correlations[t]
                           + self_correlations[t+r])/(r*r)
            radicand = ((c2*c2-c1*c1)*(c2*smooth_norm-s2*s2))
            check("full trace retained supercurrent smoothing N="+str(N),
                  0 <= exact_norm <= smooth_norm
                  and c2*exact_norm-s2*s2 >= 0)
            check("full trace complete transverse Gram bound N="+str(N),
                  (2*determinant-W)**2 <= radicand)
            needed = sharp*contrast-2*determinant
            check("full trace direct determinant lower enclosure N="+str(N),
                  radicand >= 0 and (needed <= 0 or needed*needed <= radicand))
            row["three_selfcorrelations"] = {
                str(u): rational(self_correlations[u]) for u in (t-r, t, t+r)}
            row["s2"] = rational(s2)
            row["lower_enclosure_radicand"] = rational(radicand)
        receipts.append(row)
    return {"states": 64, "complex_modes": 6, "spinor_entries": 4,
            "nonzero_entries_per_dense_source": 8192, "periods": receipts}


def canonical_full_obstruction():
    dimension = 64
    exponents = [i.bit_count() for i in range(dimension)]
    annihilation = []
    for mode in range(6):
        matrix = [[0]*dimension for _ in range(dimension)]
        for j in range(dimension):
            if (j >> mode) & 1:
                i = j ^ (1 << mode)
                matrix[i][j] = (-1)**((j & ((1 << mode)-1)).bit_count())
        annihilation.append(matrix)

    def coherent_mark(weights):
        rows = []
        for spin in range(2):
            rows.append([[sum(weights[color]*annihilation[2*color+spin][i][j]
                              for color in range(3))
                          for j in range(dimension)] for i in range(dimension)])
        raw = [rows[0], rows[1], negate(transpose(rows[1])), transpose(rows[0])]
        return [[[Q(raw[a][i][j], 1 << (exponents[i]+exponents[j]))
                  for j in range(dimension)] for i in range(dimension)]
                for a in range(4)]

    chi = coherent_mark([1, 1, 1])
    chi_electric = coherent_mark([1, 2, 3])
    electric = [[[GAMMA0[a]*chi_electric[a][i][j]
                  for j in range(dimension)] for i in range(dimension)]
                for a in range(4)]
    supercurrent = [[[GAMMA0[a]*chi[a][i][j]-2*electric[a][i][j]
                      for j in range(dimension)] for i in range(dimension)]
                    for a in range(4)]
    check("canonical complete current coherent adjoint", adjoint_check(chi))
    check("canonical complete supercurrent coherent adjoint",
          adjoint_check(supercurrent, -1))
    check("canonical all six modes participate",
          all(any(chi[a][i][j] != 0 and annihilation[mode][i][j] != 0
                  for a in range(4) for i in range(dimension)
                  for j in range(dimension)) for mode in range(6)))
    check("canonical every state participates in both currents",
          all(any(chi[a][i][j] and supercurrent[a][i][j]
                  for a in range(4) for j in range(dimension))
              for i in range(dimension)))
    operators = chi+supercurrent
    gram = s.Matrix([[sum(operators[a][i][j]*operators[b][i][j]
                         for i in range(dimension) for j in range(dimension))
                      for b in range(8)] for a in range(8)])
    check("canonical all eight marked spinor operators linearly independent",
          gram.det() > 0)

    cc = [coefficients(chi, chi, gamma) for gamma in (True, False)]
    cs = [coefficients(chi, supercurrent, gamma) for gamma in (True, False)]
    ce = [coefficients(chi, electric, gamma) for gamma in (True, False)]
    ss = coefficients(supercurrent, supercurrent)
    receipts = []
    for N in (12, 15, 18, 21):
        t = N//3
        partition, trace = trace_data(exponents, N)
        exact_partition = (1+Q(1, 2)**N)**6
        c1, c2 = [trace(coefficient, t) for coefficient in cc]
        d1, d2 = [difference(trace, coefficient, t) for coefficient in cc]
        tau1, tau2 = [difference(trace, coefficient, t) for coefficient in ce]
        s1, s2 = [difference(trace, coefficient, t) for coefficient in cs]
        denominator = N**3*(1+Q(1, 2)**N)
        exact_c1 = 6*(Q(1, 2)**(N-t)-Q(1, 2)**t)/denominator
        exact_c2 = 6*(Q(1, 2)**t+Q(1, 2)**(N-t))/denominator
        constant = Q(144)*Q(1, 2)**N/(N**6*(1+Q(1, 2)**N)**2)
        check("canonical complete partition N="+str(N), partition == exact_partition)
        check("canonical exact full readouts N="+str(N),
              c1 == exact_c1 and c2 == exact_c2)
        check("canonical strictly positive constant Lorentz square N="+str(N),
              c2*c2-c1*c1 == constant > 0)
        check("canonical zero Wronskian N="+str(N), c1*d1-c2*d2 == 0)
        check("canonical independent-current mixed traces N="+str(N),
              tau1 == 2*d2 and tau2 == 2*d1 and s1 == -3*d2 and s2 == -3*d1)
        check("canonical simultaneous Ward and determinant zero N="+str(N),
              c1*tau2-c2*tau1 == 0 and s2*tau1-s1*tau2 == 0)
        check("canonical both source self-pairings strictly positive N="+str(N),
              trace(cc[1], t) > 0 and trace(ss, t) > 0)
        receipts.append({"N": N, "t": t, "partition": rational(partition),
                         "c1": rational(c1), "c2": rational(c2),
                         "constant_Lorentz_square": rational(constant),
                         "wronskian": "0/1", "determinant": "0/1",
                         "ward_numerator": "0/1"})
    return {"states": 64, "complex_modes": 6, "spinor_entries": 4,
            "color_weights": [[1, 1, 1], [1, 2, 3]],
            "eight_operator_Gram_determinant": str(gram.det()),
            "periods": receipts,
            "scope": "Canonical auxiliary system; no Wilson clover or gauge law."}


def negative_controls():
    def sh(base, power):
        return (base**power-base**(-power))/2

    def ch(base, power):
        return (base**power+base**(-power))/2

    base = Q(2)
    W = sh(base, 1)*sh(base, 3)*ch(base, 3)
    false_Leibniz = (ch(base, 4)**2-ch(base, 2)**2)/4
    check("centered difference has no continuum product rule",
          W == Q(12285, 1024) and false_Leibniz == Q(61425, 4096)
          and false_Leibniz > W)

    base = Q(11, 10)
    W = sh(base, 1)*sh(base, 3)*ch(base, 3)
    contrast = ch(base, 3)**2-1
    ratio_even = W/contrast
    check("doubling even sharp coefficient fails",
          Q(1, 3) < ratio_even < Q(2, 3))
    W = sh(base, 2)*sh(base, 5)*ch(base, 5)
    contrast = ch(base, 5)**2-ch(base, 1)**2
    ratio_odd = W/contrast
    check("doubling odd sharp coefficient fails",
          Q(5, 12) < ratio_odd < Q(5, 6))

    N, t = 18, 6
    denominator = N**3*(1+Q(1, 2)**N)
    forward = 6*Q(1, 2)**t/denominator
    backward = 6*Q(1, 2)**(N-t)/denominator
    check("omitted backward orientation changes original correlator",
          forward != forward+backward and backward > 0)
    check("omitted backward orientation destroys positive constant term",
          (forward+backward)**2-(backward-forward)**2
          == 4*forward*backward > 0
          and forward*forward-(-forward)**2 == 0)
    return {
        "discrete_Wronskian": "12285/1024",
        "false_continuum_product_rule": "61425/4096",
        "even_Wronskian_over_contrast": rational(ratio_even),
        "odd_Wronskian_over_contrast": rational(ratio_odd),
        "complete_thermal_constant_term": rational(4*forward*backward)
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true",
                        help="Compare with the frozen exact certificate.")
    args = parser.parse_args()
    source_rows = source_pins()
    certificate = {
        "title": "Sharp full-current two-time lower bound: exact algebra",
        "author": "Li Botao / ChatGPT GPT-6 Astra Pro /root/b08_force_signal",
        "date": "2026-11-26 America/Los_Angeles",
        "scientific_input": "7dba9ad120ce6151420eb2d4e7b653d873c5bbac",
        "sources": source_rows,
        "symbolic": symbolic_identities(),
        "dense_full_fixture": dense_full_fixture(),
        "canonical_full_obstruction": canonical_full_obstruction(),
        "negative_controls": negative_controls(),
    }
    certificate["named_assertions"] = CHECKS
    certificate["assertion_count"] = len(CHECKS)
    content = json.dumps(certificate, indent=2, sort_keys=True)+"\n"
    path = ROOT / "physical_current_two_time_bound_certificate.json"
    if args.check:
        if not path.exists() or path.read_text() != content:
            raise AssertionError("frozen certificate mismatch")
        print("PASS: "+str(len(CHECKS))
              +" named exact assertions; frozen certificate matches.")
    else:
        path.write_text(content)
        print("PASS: "+str(len(CHECKS))
              +" named exact assertions; wrote exact certificate.")


if __name__ == "__main__":
    main()

