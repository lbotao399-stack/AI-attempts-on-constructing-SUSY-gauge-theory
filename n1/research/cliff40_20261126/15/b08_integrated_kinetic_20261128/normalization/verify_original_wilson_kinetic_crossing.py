#!/usr/bin/env python3
"""Exact original-Wilson checks; the arbitrary-period proof is in the note."""

import argparse
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path

import sympy as sp


checks = []


def check(name, assertion, detail):
    if not bool(assertion):
        raise AssertionError(name)
    checks.append({"name": name, "passed": True, "detail": detail})


def zero(matrix):
    return all(sp.simplify(value) == 0 for value in matrix)


def pfaffian(matrix):
    matrix = sp.ImmutableMatrix(matrix)

    @lru_cache(None)
    def recurse(indices):
        if not indices:
            return sp.Integer(1)
        first = indices[0]
        return sp.expand(sum(
            (-1) ** (j + 1) * matrix[first, indices[j]]
            * recurse(indices[1:j] + indices[j + 1:])
            for j in range(1, len(indices))
            if matrix[first, indices[j]] != 0
        ))

    return recurse(tuple(range(matrix.rows)))


sigma = [sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]),
         sp.diag(1, -1)]
identity_two, zero_two = sp.eye(2), sp.zeros(2)
# These are exactly the inherited original Wilson current verifier's frame.
gamma = [zero_two.row_join(identity_two).col_join(
    identity_two.row_join(zero_two))]
gamma += [zero_two.row_join(sp.I*a).col_join(
    (-sp.I*a).row_join(zero_two)) for a in sigma]
gamma5_spin = gamma[0]*gamma[1]*gamma[2]*gamma[3]
C_spin = gamma[2]*gamma[0]
C = sp.kronecker_product(C_spin, sp.eye(3))
gamma5 = sp.kronecker_product(gamma5_spin, sp.eye(3))
I12 = sp.eye(12)

check("complete Clifford and charge relations",
      zero(C_spin.T + C_spin)
      and zero(C_spin.conjugate().T * C_spin - sp.eye(4))
      and all(zero(g.conjugate().T - g) for g in gamma)
      and all(zero(gamma[i] * gamma[j] + gamma[j] * gamma[i]
                   - (2 if i == j else 0) * sp.eye(4))
              for i in range(4) for j in range(4))
      and all(zero(C_spin * g + g.T * C_spin) for g in gamma)
      and all(zero(g * gamma5_spin + gamma5_spin * g) for g in gamma),
      "Every spinor and all four Clifford generators are present.")

k, s, m, z, epsilon = sp.symbols("k s m z epsilon", real=True)


def circle_reduce(expression):
    return sp.rem(sp.Poly(sp.expand(expression), s),
                  sp.Poly(s ** 2 - 2 * k + k ** 2, s)).as_expr().expand()


R0 = sp.diag(-1, -1, 1)
R1 = sp.Matrix([[1 - k, 0, s], [0, 1, 0], [-s, 0, 1 - k]])
T = [-R0, R1, sp.eye(3), sp.eye(3)]
K_color = sum((sp.eye(3) - (v + v.T) / 2 for v in T), sp.zeros(3))
K = sp.kronecker_product(sp.eye(4), K_color)
anti = sum((sp.kronecker_product(gamma[j], (T[j] - T[j].T) / 2)
            for j in range(4)), sp.zeros(12))
D = K + anti + m * I12

check("all original directions in the exceptional Fourier symbol",
      zero(K_color - sp.diag(k, 0, k + 2))
      and zero(anti - s * sp.kronecker_product(
          gamma[1], sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])))
      and zero((C * D).T + C * D)
      and zero(D.conjugate().T - gamma5 * D * gamma5),
      "Original temporal sign, both temporal hops and all spatial hops retained.")

physical = circle_reduce(pfaffian(C * D) / pfaffian(C))
check("direct twelve-coordinate original Pfaffian",
      sp.expand(physical - m ** 2 * (m + 2 * k) ** 2 * (m + 2) ** 2) == 0,
      "A direct Pfaffian recursion yields the entire degree-six mass polynomial.")

absolute_H = sp.kronecker_product(sp.eye(4), sp.diag(-m-k, -m, m+k+2))
correction = absolute_H - K - m * I12
comparison = circle_reduce(pfaffian(C * (D + correction)) / pfaffian(C))
comparison_expected = m ** 2 * ((-m-k) * (m+k+2) + 2*k-k**2) ** 2
check("direct twelve-coordinate kinetic comparison Pfaffian",
      sp.expand(comparison - comparison_expected) == 0
      and zero(absolute_H ** 2 - (K + m * I12) ** 2),
      "The exact full absolute-Hermitian matrix for -3k < m < -k is retained.")

interpolation = D + (1+z)*correction/2
interpolation_pf = circle_reduce(pfaffian(C*interpolation)/pfaffian(C))
at_crossing = sp.expand(interpolation_pf.subs(m, -2*k))
check("full original kinetic polynomial at its crossing",
      sp.expand(at_crossing-4*k**4*(2-k)**2*z**2*(z+1)**2) == 0
      and sp.degree(at_crossing, z) == 4,
      "No coefficient truncation: the complete polynomial has degree four.")

even = sum(at_crossing.coeff(z, j) for j in range(0, 5, 2))
odd = sum(at_crossing.coeff(z, j) for j in range(1, 5, 2))
check("exact original-Wilson even/odd boundary",
      sp.expand(even-odd) == 0
      and sp.expand(even-8*k**4*(2-k)**2) == 0,
      "Both full coefficient sums equal 8 k^4 (2-k)^2 before the common other-mode factor.")

kernel = sp.zeros(12, 4)
for a in range(4):
    for b in range(4):
        kernel[3*a, b] = (2-k) * int(a == b)
        kernel[3*a+2, b] = s * gamma[1][a, b]
kernel_image = D.subs(m, -2*k) * kernel
eight_indices = [3*a+c for a in range(4) for c in (1, 2)]
eight_minor = D.subs(m, -2*k).extract(eight_indices, eight_indices).det()
check("exact four-spinor crossing kernel and complete rank",
      all(circle_reduce(v) == 0 for v in kernel_image)
      and sp.expand(eight_minor - (-2*k)**4*(2-k)**4) == 0
      and all(circle_reduce(v) == 0 for v in
              kernel.conjugate().T*kernel-2*(2-k)*sp.eye(4)),
      "Four independent null columns plus an invertible eight-entry principal minor.")

crossing_correction = correction.subs(m, -2*k)
check("exact correction rank and trace",
      crossing_correction.rank() == 8
      and sp.expand(sp.trace(crossing_correction)-24*k) == 0,
      "Full correction rank eight and trace 24k at every crossing.")

wilson_domination = 2*K - anti.conjugate().T*anti
check("the Wilson derivative-kinetic constraint is satisfied",
      all(circle_reduce(v) == 0 for v in wilson_domination
          - sp.kronecker_product(sp.eye(4), sp.diag(k**2, 0, 4+k**2))),
      "Even the stronger A†A <= 2K holds in this full factor; the global bound is 8K.")

ratio = sp.cancel(comparison/physical)
expected_ratio = (((-m-k)*(m+k+2)+2*k-k**2)/((m+2*k)*(m+2)))**2
check("full-factor exact ratio",
      sp.cancel(ratio-expected_ratio) == 0,
      "All other Fourier factors are equal by the arbitrary-period proof.")

crossing_ratio = sp.cancel(ratio.subs(m, -2*k+epsilon))
expected_crossing = ((2*k*(2-k)-2*(1-k)*epsilon-epsilon**2)
                     /(epsilon*(2-2*k+epsilon)))**2
check("exact crossing formula and pole coefficient",
      sp.cancel(crossing_ratio-expected_crossing) == 0
      and sp.simplify(sp.limit(epsilon**2*crossing_ratio, epsilon, 0)
                      -(k*(2-k)/(1-k))**2) == 0,
      "The complete positive ratio has an exact second-order pole.")

# Complete N=3 Fourier fixture. This checks every original thermal/spatial label.
# Its non-admission as a B08 period is explicit in the proof and certificate.
N = 3
r = sp.Rational(1, 1000)
k_value = 8*r**2/(1+r**2)**2
s_value = 4*r*(1-r**2)/(1+r**2)**2
R1_value = R1.subs({k:k_value, s:s_value})
U1 = (1-r**2)/(1+r**2)*sp.eye(2) - 2*r/(1+r**2)*sp.I*sigma[1]
actual_adj = sp.Matrix([[sp.simplify(sp.trace(sigma[a]*U1*sigma[b]*U1.conjugate().T)/2)
                       for b in range(3)] for a in range(3)])
check("compact fundamental links produce the stated adjoint links",
      zero(U1.conjugate().T*U1-sp.eye(2)) and sp.simplify(U1.det()-1) == 0
      and zero(actual_adj-R1_value),
      "Every entry is rational complex; no trigonometric rounding is used.")

thermal_angles = [sp.pi/3, sp.pi, 5*sp.pi/3]
spatial_angles = [0, 2*sp.pi/3, 4*sp.pi/3]
temporal_forward = sp.Matrix([[0,1,0],[0,0,1],[-1,0,0]])
spatial_forward = sp.Matrix([[0,1,0],[0,0,1],[1,0,0]])
thermal_fourier = sp.Matrix([[sp.expand_complex(sp.exp(sp.I*p*x))
                             for p in thermal_angles] for x in range(3)])
spatial_fourier = sp.Matrix([[sp.expand_complex(sp.exp(sp.I*p*x))
                             for p in spatial_angles] for x in range(3)])
check("complete temporal and spatial Fourier transformations",
      zero(thermal_fourier.conjugate().T*thermal_fourier-3*sp.eye(3))
      and zero(spatial_fourier.conjugate().T*spatial_fourier-3*sp.eye(3))
      and zero(temporal_forward*thermal_fourier-thermal_fourier*sp.diag(
          *[sp.expand_complex(sp.exp(sp.I*p)) for p in thermal_angles]))
      and zero(spatial_forward*spatial_fourier-spatial_fourier*sp.diag(
          *[sp.expand_complex(sp.exp(sp.I*p)) for p in spatial_angles])),
      "The four complete transforms account for all 3^4 labels and 972 physical coordinates.")

other_checks = []
charge_checks = []
special_count = 0
for labels in product(range(3), repeat=4):
    angles = [thermal_angles[labels[0]]] + [spatial_angles[j] for j in labels[1:]]
    rotations = [R0, R1_value, sp.eye(3), sp.eye(3)]
    shifts = [sp.expand_complex(sp.exp(sp.I*p))*R for p,R in zip(angles,rotations)]
    color_kinetic = sum((sp.eye(3)-(Tj+Tj.conjugate().T)/2 for Tj in shifts), sp.zeros(3))
    if labels == (1,0,0,0):
        special_count += 1
        assert zero(color_kinetic-sp.diag(k_value,0,k_value+2))
    else:
        lower = color_kinetic - sp.Rational(2,9)*sp.eye(3)
        minors = [sp.simplify(lower[:j,:j].det()) for j in (1,2,3)]
        assert all(v.is_Rational and v > 0 for v in minors), (labels,minors)
        other_checks.append({"labels":labels,"leading_minors":[str(v) for v in minors]})
    physical_symbol = sp.kronecker_product(sp.eye(4),color_kinetic-2*k_value*sp.eye(3))
    physical_symbol += sum((sp.kronecker_product(gamma[j],(shifts[j]-shifts[j].conjugate().T)/2)
                           for j in range(4)), sp.zeros(12))
    opposite_shifts = [v.conjugate() for v in shifts]
    opposite_color = sum((sp.eye(3)-(v+v.conjugate().T)/2 for v in opposite_shifts),sp.zeros(3))
    opposite_symbol = sp.kronecker_product(sp.eye(4),opposite_color-2*k_value*sp.eye(3))
    opposite_symbol += sum((sp.kronecker_product(gamma[j],(opposite_shifts[j]-opposite_shifts[j].conjugate().T)/2)
                           for j in range(4)),sp.zeros(12))
    assert zero(C*physical_symbol-opposite_symbol.T*C),labels
    assert zero(physical_symbol.conjugate().T-gamma5*physical_symbol*gamma5),labels
    charge_checks.append(labels)

check("all 80 remaining physical Fourier factors satisfy the exact kinetic bound",
      special_count == 1 and len(other_checks) == 80,
      "Sylvester's criterion is checked with exact positive rational minors, for each full three-color factor.")
check("all 81 physical Fourier factors retain charge and chirality pairing",
      len(charge_checks) == 81,
      "Charge pairs each label with its opposite; all 972 physical coordinates remain.")

N_admitted = 39
r_admitted = sp.Rational(1,100000)
k_admitted = 8*r_admitted**2/(1+r_admitted**2)**2
check("exact admitted-period and degree-four-tube fixture",
      N_admitted%3 == 0 and N_admitted>=36 and N_admitted%2 == 1
      and 3*k_admitted < sp.Rational(1,36864*N_admitted**2)
      and k_admitted < sp.Rational(1,32*N_admitted**2),
      f"N=39, r=1/100000, k={k_admitted}; all nearby test masses are inside the published tube.")

ratios = []
for denominator in (2,8,32):
    mass_value = -2*k_admitted+k_admitted/denominator
    value = sp.cancel(ratio.subs({k:k_admitted,m:mass_value}))
    physical_value = sp.cancel(physical.subs({k:k_admitted,m:mass_value}))
    assert physical_value > 0 and value > 1
    ratios.append({"epsilon_over_k":f"1/{denominator}","ratio":str(value)})
check("exact positive-vacuum ratios near an admitted-period crossing",
      sp.Rational(ratios[2]["ratio"])>sp.Rational(ratios[1]["ratio"])>sp.Rational(ratios[0]["ratio"]),
      ratios)

parser=argparse.ArgumentParser()
parser.add_argument("--output",type=Path,default=Path(__file__).with_name("original_wilson_kinetic_crossing_certificate.json"))
args=parser.parse_args()
report={
    "schema_version":1,
    "author":"ChatGPT, GPT-6 Astra Pro, /root/normalization",
    "human_operator":"Li Botao",
    "input_commit":"c8445b5a2f305f4a6599b312748db00fc878ce47",
    "all_checks_passed":True,
    "declared_grouped_check_count":len(checks),
    "checks":checks,
    "complete_finite_fixture":{"period":3,"fourier_labels":81,"physical_coordinates":972,
                               "other_factor_minors":other_checks},
    "admitted_scalar_fixture":{"period":N_admitted,"r":str(r_admitted),"k":str(k_admitted),"ratios":ratios},
    "scope":"Exact finite polynomial and complete original N=3 Fourier checks. The arbitrary-period theorem is an analytic argument, not a finite-test claim; no integrated-normalization or score claim.",
}
report["verifier_sha256"]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
args.output.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"passed":True,"declared_grouped_check_count":len(checks),"certificate":str(args.output)}))
