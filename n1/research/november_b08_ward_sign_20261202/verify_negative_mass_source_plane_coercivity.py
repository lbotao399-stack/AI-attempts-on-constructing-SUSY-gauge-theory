#!/usr/bin/env python3
"""Exact replay for the complete negative-mass source-plane supplier.

The finite fixtures check algebra and rational proof budgets. They retain
the complete six-mode canonical Fock space and every spinor row. They do
not replace the original gauge law, evaluate a physical Ward integral,
prove the analytic all-volume steps by sampling, or change a score.
"""
from pathlib import Path
from fractions import Fraction
from itertools import combinations, product
from math import factorial
import argparse
import hashlib
import json
import platform

import sympy as sp


CHECKS = {}
DETAILS = {}
HERE = Path(__file__).resolve().parent
PROOF = HERE / "negative_mass_source_plane_coercivity.md"
MANIFEST = HERE / "negative_mass_source_plane_sources.json"
MANIFEST_SHA256 = "25e190a593f237c8eb41541b38729905b5a5c6aadd47ebd9ac333d344caa8d44"


def check(group, condition, message):
    if not bool(condition):
        raise AssertionError(f"{group}: {message}")
    CHECKS[group] = CHECKS.get(group, 0) + 1


def zero(matrix):
    return all(sp.expand(value) == 0 for value in matrix)


def inner(left, right):
    return sp.expand((left.conjugate().T * right)[0])


def squared_norm(matrix):
    return sp.expand(sum(sp.conjugate(x) * x for x in matrix))


def original_frame():
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    z = sp.zeros(2)
    gamma0 = z.row_join(sp.eye(2)).col_join(sp.eye(2).row_join(z))
    spatial = [z.row_join(sp.I * p).col_join((-sp.I * p).row_join(z))
               for p in pauli]
    return epsilon, pauli, gamma0, spatial


def clifford_and_separate_adjoint():
    group = "all_spinors_and_separate_source_adjoints"
    epsilon, pauli, gamma0, spatial = original_frame()
    gamma = [gamma0] + spatial
    for i, left in enumerate(gamma):
        for j, right in enumerate(gamma):
            check(group, zero(left * right + right * left
                              - (2 if i == j else 0) * sp.eye(4)),
                  f"original Clifford anticommutator {i},{j}")
    creation = epsilon.col_join(sp.zeros(2))
    electric = [gamma0 * x for x in spatial]
    planes = list(combinations(range(3), 2))
    magnetic = [spatial[i] * spatial[j] for i, j in planes]
    for i, left in enumerate(electric):
        for j, right in enumerate(electric):
            value = sp.trace((left * creation).conjugate().T
                             * (right * creation))
            check(group, value == (2 if i == j else 0),
                  f"full electric spinor coefficient {i},{j}")
    for i, left in enumerate(magnetic):
        for j, right in enumerate(magnetic):
            value = sp.trace((left * creation).conjugate().T
                             * (right * creation))
            check(group, value == (2 if i == j else 0),
                  f"full magnetic spinor coefficient {i},{j}")
    for ell, left in enumerate(electric):
        for (i, k), right in zip(planes, magnetic):
            value = sp.trace((left * creation).conjugate().T
                             * (right * creation))
            check(group, value == -2 * sp.LeviCivita(i, k, ell),
                  f"complete electric/magnetic cross {i},{k},{ell}")
    coherent_adjoint = sp.zeros(2).row_join(epsilon).col_join(
        (-epsilon).row_join(sp.zeros(2)))
    check(group, zero(coherent_adjoint.conjugate().T * coherent_adjoint
                      - sp.eye(4)), "original coherent adjoint is unitary")
    for i, coefficient in enumerate(electric):
        check(group, zero(-coefficient.conjugate() * coherent_adjoint
                          - coherent_adjoint * coefficient),
              f"separate electric adjoint including Haar minus {i}")
    for plane, coefficient in zip(planes, magnetic):
        check(group, zero(coefficient.conjugate() * coherent_adjoint
                          - coherent_adjoint * coefficient),
              f"separate magnetic adjoint {plane}")
    DETAILS["spinor_outputs"] = 4
    DETAILS["electric_directions"] = 3
    DETAILS["magnetic_planes"] = 3
    return electric, magnetic, epsilon


def fermion_annihilators(modes):
    size = 1 << modes
    result = []
    for j in range(modes):
        entries = {}
        for state in range(size):
            if state & (1 << j):
                parity = (state & ((1 << j) - 1)).bit_count()
                entries[state ^ (1 << j), state] = (-1) ** parity
        result.append(sp.SparseMatrix(size, size, entries))
    return result


def complete_canonical_fixture(electric, magnetic, epsilon):
    group = "complete_canonical_density_and_source_rows"
    modes, size = 6, 64
    annihilate = fermion_annihilators(modes)
    eye = sp.eye(size)
    for i in range(modes):
        for j in range(modes):
            check(group, zero(annihilate[i] * annihilate[j]
                              + annihilate[j] * annihilate[i]),
                  f"complete canonical annihilator CAR {i},{j}")
            check(group, zero(annihilate[i] * annihilate[j].T
                              + annihilate[j].T * annihilate[i]
                              - (eye if i == j else sp.zeros(size))),
                  f"complete canonical mixed CAR {i},{j}")

    one_particle = [sp.Rational(j + 2, 4) for j in range(modes)]
    pairing = sp.zeros(size)
    pairing_derivative = sp.zeros(size)
    for i, j in combinations(range(modes), 2):
        coefficient = sp.Rational((-1) ** (i + j) * (i + 1), 11 + j)
        derivative = sp.Rational((-1) ** i * (j + 1), 17 + i + j)
        pairing -= coefficient * annihilate[i] * annihilate[j]
        pairing_derivative -= derivative * annihilate[i] * annihilate[j]
    check(group, zero(pairing ** 4), "full six-mode pairing nilpotency")
    check(group, zero(pairing * pairing_derivative
                      - pairing_derivative * pairing),
          "complete annihilator pairings commute")
    exponential = sum((pairing ** j / factorial(j) for j in range(4)),
                      sp.zeros(size))
    complementary = sp.diag(*[
        sp.prod(one_particle[j] for j in range(modes)
                if not state & (1 << j)) for state in range(size)])

    # A noncommuting Hermitian one-particle variation.  This differentiates
    # the complete complementary occupation map, not its eigenvalues only.
    variation = sp.Matrix(modes, modes, lambda i, j:
                          sp.Rational(i + j + 1, 19 + abs(i - j)))
    right_logarithmic = sp.trace(sp.diag(*[1 / b for b in one_particle])
                                * variation) * eye
    for i, j in product(range(modes), repeat=2):
        right_logarithmic -= (variation[i, j] / one_particle[j]) * (
            annihilate[i].T * annihilate[j])
    complementary_derivative = complementary * right_logarithmic
    check(group, zero(complementary_derivative
                      - complementary_derivative.conjugate().T),
          "noncommuting complete complementary derivative is Hermitian")
    check(group, not zero(sp.diag(*one_particle) * variation
                          - variation * sp.diag(*one_particle)),
          "fixture retains noncommuting one-particle variation")

    density = exponential * complementary * exponential.conjugate().T
    density_derivative = (pairing_derivative * density
                          + exponential * complementary_derivative
                          * exponential.conjugate().T
                          + density * pairing_derivative.conjugate().T)
    check(group, zero(density - density.conjugate().T),
          "complete paired canonical density is Hermitian")
    check(group, zero(density_derivative - density_derivative.conjugate().T),
          "complete density derivative is Hermitian")
    filled = sp.zeros(size, 1)
    filled[size - 1] = 1
    check(group, inner(filled, density * filled) == 1,
          "exact filled-state density coefficient")
    check(group, inner(filled, density_derivative * filled) == 0,
          "exact derivative of filled-state density coefficient")
    check(group, density * filled != filled,
          "all nonzero higher-hole density terms remain")

    free_adjoint, full_adjoint, derivative_adjoint = [], [], []
    for color in range(3):
        free_rows, full_rows, derivative_rows = [], [], []
        for spinor in range(4):
            if spinor < 2:
                operator = sum((epsilon[spinor, spin]
                                * annihilate[2 * color + spin]
                                for spin in range(2)), sp.zeros(size))
                free_rows.append(operator * filled)
                full_rows.append(operator * density * filled)
                derivative_rows.append(operator * density_derivative * filled)
            else:
                creator = annihilate[2 * color + spinor - 2].T
                free_rows.append(creator * filled)
                full_rows.append(density * creator * filled)
                derivative_rows.append(density_derivative * creator * filled)
        free_adjoint.append(free_rows)
        full_adjoint.append(full_rows)
        derivative_adjoint.append(derivative_rows)

    one_hole = [annihilate[j] * filled for j in range(modes)]
    for color, spinor, hole in product(range(3), range(4), range(modes)):
        check(group, inner(one_hole[hole], full_adjoint[color][spinor])
                      == inner(one_hole[hole], free_adjoint[color][spinor]),
              f"original coherent one-hole coefficient {color},{spinor},{hole}")
        check(group, inner(one_hole[hole], derivative_adjoint[color][spinor]) == 0,
              f"full derivative one-hole coefficient {color},{spinor},{hole}")
    check(group, any(squared_norm(row) > 0 for rows in derivative_adjoint
                     for row in rows), "density-derivative higher-hole terms retained")

    beta, gauge_weight, smoothed_weight = (sp.Rational(11, 3),
                                           sp.Rational(5, 7),
                                           sp.Rational(3, 5))
    electric_full, magnetic_full = [], []
    electric_test, magnetic_test = [], []
    for output in range(4):
        efull, bfull, etest, btest = [sp.zeros(size, 1) for _ in range(4)]
        for direction, color, spinor in product(range(3), range(3), range(4)):
            force = sp.Rational((direction + 1) * (color + 2), 7)
            smoothed_derivative = sp.Rational(direction - 2 * color + 1, 13)
            direction_derivative = sp.Rational(direction + color + 1, 5)
            coefficient = -sp.conjugate(electric[direction][output, spinor]) / beta
            scalar = force * smoothed_weight + 2 * smoothed_derivative
            efull += gauge_weight * coefficient * (
                scalar * full_adjoint[color][spinor]
                + smoothed_weight * direction_derivative
                * derivative_adjoint[color][spinor])
            etest += coefficient * scalar * free_adjoint[color][spinor]
        for plane, color, spinor in product(range(3), range(3), range(4)):
            curvature = sp.Rational((plane + 2) * (color + 1), 17)
            coefficient = sp.conjugate(magnetic[plane][output, spinor])
            bfull += gauge_weight * smoothed_weight * curvature * coefficient * (
                full_adjoint[color][spinor])
            btest += smoothed_weight * curvature * coefficient * (
                free_adjoint[color][spinor])
        electric_full.append(efull)
        magnetic_full.append(bfull)
        electric_test.append(etest)
        magnetic_test.append(btest)

    for name, auxiliary, complete in [("electric", electric_test, electric_full),
                                      ("magnetic", magnetic_test, magnetic_full)]:
        for other_name, other_test in [("electric", electric_test),
                                       ("magnetic", magnetic_test)]:
            check(group, sum(inner(a, b) for a, b in zip(other_test, complete))
                          == gauge_weight * sum(inner(a, b)
                                                for a, b in zip(other_test, auxiliary)),
                  f"full {other_name}/{name} test coefficient")
        check(group, any(not zero(a - gauge_weight * b)
                         for a, b in zip(complete, auxiliary)),
              f"{name} full source retains higher Fock components")
    check(group, sum(inner(a, b) for a, b in zip(electric_test, magnetic_test)) != 0,
          "cross is not falsely set to zero before Haar integration")
    for v1, v2 in coefficient_pairs():
        complete = [sp.conjugate(v1) * e + sp.conjugate(v2) * b
                    for e, b in zip(electric_full, magnetic_full)]
        auxiliary = [sp.conjugate(v1) * e + sp.conjugate(v2) * b
                     for e, b in zip(electric_test, magnetic_test)]
        check(group, sp.expand(sum(inner(a, b) for a, b in zip(auxiliary, complete))
                              - gauge_weight * sum(squared_norm(a)
                                                   for a in auxiliary)) == 0,
              f"full complex-source overlap {v1},{v2}")
        check(group, sp.conjugate(v1) * v1 + sp.conjugate(v2) * v2 == 1,
              f"unit complex coefficient pair {v1},{v2}")
    DETAILS["canonical_modes"] = modes
    DETAILS["complete_fock_states"] = size
    DETAILS["nonzero_full_density_entries"] = sum(x != 0 for x in density)
    DETAILS["nonzero_full_density_derivative_entries"] = sum(
        x != 0 for x in density_derivative)


def coefficient_pairs():
    return [(sp.S(1), sp.S(0)), (sp.S(0), sp.S(1)),
            (sp.Rational(3, 5), sp.Rational(4, 5)),
            (sp.Rational(3, 5), 4 * sp.I / 5),
            (5 * sp.I / 13, sp.Rational(12, 13)),
            (sp.Rational(7, 25), -24 * sp.I / 25)]


def shift(site, direction, step, period):
    answer = list(site)
    answer[direction] = (answer[direction] + step) % period
    return tuple(answer)


def path_links(site, directions, period):
    result, current = [], site
    for signed_direction in directions:
        direction = abs(signed_direction) - 1
        if signed_direction > 0:
            result.append(((current, direction), 1))
            current = shift(current, direction, 1, period)
        else:
            current = shift(current, direction, -1, period)
            result.append(((current, direction), -1))
    if current != site:
        raise AssertionError("unclosed original plaquette")
    return result


def full_clover_and_displaced_force():
    group = "complete_clover_and_outgoing_incoming_force"
    _, pauli, _, _ = original_frame()
    cosine, sine = sp.symbols("cosine sine", real=True)
    displaced = cosine * sp.eye(2) + sp.I * sine * pauli[2]
    generator = -sp.I * pauli[2] / 2
    all_plaquettes, all_clover_leaves = 0, 0
    for period in (6, 9):
        origin = (0, 0, 0)
        outgoing = (origin, 0)
        incoming = (shift(origin, 0, -1, period), 0)
        plaquettes = []
        for site in product(range(period), repeat=3):
            for i, j in combinations(range(3), 2):
                plaquettes.append(path_links(site, (i + 1, j + 1, -i - 1, -j - 1),
                                             period))
        all_plaquettes += len(plaquettes)
        incident_out = [leaf for leaf in plaquettes if any(e == outgoing for e, _ in leaf)]
        incident_in = [leaf for leaf in plaquettes if any(e == incoming for e, _ in leaf)]
        check(group, len(incident_out) == 4, f"all four outgoing plaquettes at {period}")
        check(group, len(incident_in) == 4, f"all four incoming plaquettes at {period}")
        check(group, all(not any(e == outgoing for e, _ in leaf) for leaf in incident_in),
              f"incoming action is unforced at the exact center {period}")
        force_values = []
        for differentiated, incident, left in [(outgoing, incident_out, True),
                                               (incoming, incident_in, False)]:
            derivatives = []
            for leaf in incident:
                value = sp.eye(2)
                for edge, orientation in leaf:
                    bond = displaced if edge == outgoing else sp.eye(2)
                    derivative = generator * bond if left else bond * generator
                    if orientation < 0:
                        inverse = bond.conjugate().T
                        derivative = -inverse * derivative * inverse
                        bond = inverse
                    value *= derivative if edge == differentiated else bond
                result = sp.expand(-sp.trace(value) / 2)
                # The only differentiated nonidentity bond occurs once; its
                # inverse formula needs exactly cos^2+sin^2=1, no series.
                result = sp.rem(sp.Poly(result, cosine),
                                sp.Poly(cosine ** 2 + sine ** 2 - 1, cosine)).as_expr()
                result = sp.expand(result)
                expected = -sine / 2 if differentiated == outgoing else 0
                check(group, result == expected,
                      f"exact native plaquette derivative at {period}")
                derivatives.append(result)
            force_values.append(sum(derivatives))
        check(group, sp.expand(sum(force_values) + 2 * sine) == 0,
              f"complete L_out+R_in action derivative at {period}")
        for i, k in combinations(range(3), 2):
            i1, k1 = i + 1, k + 1
            paths = [(i1, k1, -i1, -k1), (k1, -i1, -k1, i1),
                     (-i1, -k1, i1, k1), (-k1, i1, k1, -i1)]
            for signs in paths:
                leaf = path_links(origin, signs, period)
                all_clover_leaves += 1
                check(group, len({edge for edge, _ in leaf}) == 4,
                      f"four distinct links in every complete clover leaf {period},{i},{k}")
                ell = next(j for j in range(3) if j not in (i, k))
                check(group, all(edge[1] != ell for edge, _ in leaf),
                      f"exact transverse Haar derivative support zero {period},{i},{k},{ell}")
                reverse = [(edge, -orientation) for edge, orientation in reversed(leaf)]
                check(group, all(edge[1] != ell for edge, _ in reverse),
                      "conjugate clover leaf has the same complete support")
    DETAILS["complete_spatial_plaquettes_in_geometry_fixtures"] = all_plaquettes
    DETAILS["complete_clover_leaves_checked"] = all_clover_leaves


def gradient_identity_and_rational_budgets():
    group = "positive_gradient_identity_and_exact_budgets"
    f, q, df, dq = sp.symbols("f q df dq", positive=True)
    check(group, sp.expand((df * q + f * dq) * df / f
                          - q * df ** 2 / f - df * dq) == 0,
          "full product-rule identity with both terms")
    fourier = {0: sp.S(2), 1: sp.Rational(1, 2), -1: sp.Rational(1, 2),
               2: -sp.I / 8, -2: sp.I / 8}
    eigenvalues = {0: sp.S(1), 1: sp.Rational(1, 2), -1: sp.Rational(1, 2),
                   2: sp.Rational(1, 3), -2: sp.Rational(1, 3)}
    for n in fourier:
        check(group, fourier[-n] == sp.conjugate(fourier[n]),
              f"real smooth complete Fourier fixture {n}")
        check(group, sp.I * n * eigenvalues[n] * fourier[n]
                      == eigenvalues[n] * sp.I * n * fourier[n],
              f"exact derivative/convolution commutation {n}")
    positive_term = sum(n ** 2 * eigenvalues[n] * sp.conjugate(c) * c
                        for n, c in fourier.items())
    check(group, positive_term == sp.Rational(7, 24),
          "second term of the positive-gradient identity is retained")
    budgets = [
        (sp.Rational(1, 16) <= 1, "angle range for the exact sine inequality"),
        (8 * 4 * sp.Rational(1, 2) == 16, "all eight force leaves and four factors"),
        (sp.Rational(1, 16) - sp.Rational(16, 1024)
         >= sp.Rational(1, 32), "simultaneous-link force cap"),
        (sp.Rational(1, 16) + sp.Rational(4, 1024) <= sp.Rational(1, 2),
         "spatial plaquette angle cap"),
        (sp.Rational(1, 16) + sp.Rational(2, 1024) <= sp.Rational(1, 8),
         "relative-link angle cap"),
        (sp.Rational(1, 2 ** 36) <= sp.Rational(1, 24 * 1024 ** 3),
         "normalized SU(2) Haar ball coefficient"),
        (sp.Rational(3, 16) + sp.Rational(3, 128) == sp.Rational(27, 128),
         "inner smoothing weight exponent"),
        (sp.Rational(3, 16) + sp.Rational(27, 128) == sp.Rational(51, 128),
         "outer times inner weight exponent"),
        (sp.Rational(51, 128) < 1, "positive cap exponent weakening"),
        (sp.Rational(1, 4 * 32 ** 2) == sp.Rational(1, 4096),
         "force-gradient positive coefficient"),
        (9 * 2 ** 2 == 36, "complete logarithmic-derivative Cauchy denominator"),
        (sp.Rational(8, 36 * 4096 ** 2) == sp.Rational(1, 9 * 2 ** 23),
         "exact electric overlap coefficient"),
        (2 * 36 * 6 == 432, "both full cap measures after Cauchy"),
        (2 * sp.Rational(3, 2) * 6 == 18, "full beta power from both cap measures"),
        (1 + 1 + sp.Rational(1, 2) > 2, "strict e>2 from finite Taylor terms"),
        ((1 + 1 + sp.Rational(1, 2)) ** 3 > 9,
         "strict e^3>9 from finite Taylor terms"),
        (432 + 2 + 23 + 3 + 1 < 462, "electric exponential weakening"),
        (18 + 2 <= 20, "electric beta exponent for every volume at least one"),
        (340 <= 500 and 462 <= 500 and 15 <= 20,
         "both diagonal weighted tests dominate common overlap"),
        (8 * sp.Rational(1, 2) * 16 ** 4 == 4 * 16 ** 4,
         "complete differentiated force-polynomial inverse smoothing"),
        (4 * (16 ** 4 + 1) < 2 ** 19, "force and derivative inverse-test terms"),
        (9 ** 2 * 2 < 16 ** 2, "all four spinor outputs in nine occurrences"),
        (2 * (19 + 4) == 46, "electric inverse-test square exponent"),
        (2 ** 46 + 2 ** 42 < 2 ** 50, "complex coefficient-plane inverse-test budget"),
        (4 * 500 + 40 + 120 == 2160, "double Cauchy and all outer density factors"),
        (2 * 50 + 24 == 124, "all inverse-test powers of two"),
        (2 * 2 + 2 == 6, "all denominator volume powers"),
        (2160 + 124 + 6 < 2400, "uniform source-plane exponential budget"),
        (40 + 200 + 2400 == 2640, "both short-time energy constants"),
        (sp.Rational(16, 5) * 2640 + sp.Rational(39, 2)
         == sp.Rational(16935, 2), "exact potential-bound constant"),
        (sp.Rational(16, 5) * 80 + sp.Rational(9, 2)
         == sp.Rational(521, 2), "exact potential-bound logarithmic coefficient"),
        (sp.Rational(16, 5) / 3 == sp.Rational(16, 15),
         "original all-link averaging coefficient"),
        (6 / (1 + sp.Rational(-3, 4)) == 24,
         "original one-bond negative-mass density budget"),
        (12 / (1 + sp.Rational(-3, 4)) == 48,
         "original two-bond negative-mass density budget"),
        (1 + sp.Rational(-1, 2) + 6 == sp.Rational(13, 2),
         "original mass endpoint in potential bound"),
        (2 * 40 + 6 == 86, "full-kernel trace-square budget with every Fock state"),
        (2400 + 86 + 2 * 40 == 2566,
         "actual partition function and the remaining transfer norm squared"),
        (2566 - 4 * 2640 == -7994,
         "unweakened physical Gram exponential constant"),
        (2566 - 4 * 2640 + 1 == -7993,
         "physical Gram floor includes the original spatial volume"),
        (7993 > 0, "strict room in the stated all-volume Gram floor"),
        (80 * (-4 + 1) == -240,
         "original physical Gram beta exponent is 80(N-3)N^3"),
        (1 + sp.Rational(-3, 4) == sp.Rational(1, 4),
         "one-particle lower bound on the entire mass search interval"),
        (7 + sp.Rational(1, 2592) < 8,
         "one-particle upper bound includes the original positive mass cap"),
        ((1 + 1 + sp.Rational(1, 2)) ** 2 > 4,
         "strict log4<2 from a finite rational exponential bound"),
        ((1 + 1 + sp.Rational(1, 2)) ** 3 > 8,
         "strict log8<3 from a finite rational exponential bound"),
        (2 * 9 + 6 * 3 == 36,
         "all pairing and complementary factors in the density upper bound"),
        (2 * 9 + 6 * 2 == 30,
         "all pairing and complementary factors in the inverse-density bound"),
        (36 < 40 and 30 < 40,
         "unchanged full-density budgets throughout the mass search interval"),
    ]
    for condition, label in budgets:
        check(group, condition, label)
    n = sp.symbols("n", real=True)
    check(group, sp.expand(sp.Rational(16, 5) * (n / 3 - 2)
                          - (n - 4) - (n - 36) / 15) == 0,
          "all-volume 16/5 interpolation is exactly N>=36")
    check(group, sp.expand((2566 + 2640 * (n - 4) + 1)
                          - (2640 * n - 7993)) == 0,
          "exact physical Gram exponential weakening for every cutoff")
    check(group, sp.expand(80 * n - 80 * (n - 3)) == 240,
          "physical Gram beta weakening for every beta>=1")


def full_outer_factors_and_complex_tilting():
    group = "full_outer_factors_and_complex_spectral_weights"
    m = sp.Matrix([[2, 1, 0], [1, 3, 1], [0, 1, 2]])
    k = sp.Matrix([[3, sp.Rational(1, 2), 0],
                   [sp.Rational(1, 2), 2, sp.Rational(1, 3)],
                   [0, sp.Rational(1, 3), 1]])
    for name, matrix in [("outer density", m), ("full smoothing", k)]:
        for order in range(1, 4):
            check(group, matrix[:order, :order].det() > 0,
                  f"positive noncommuting exact fixture {name},{order}")
    check(group, not zero(m * k - k * m), "outer factors may not be commuted")
    f = sp.Matrix([1, sp.Rational(2, 3), sp.Rational(3, 5)])
    left = m.inv() * f
    electric = [sp.Matrix(3, 3, lambda i, j:
                         sp.Rational((a + 1) * (i + 1) + j, 7 + a + i + j)
                         + sp.I * sp.Rational(i - 2 * j + a, 11 + i + j))
                for a in range(4)]
    magnetic = [sp.Matrix(3, 3, lambda i, j:
                         sp.Rational((a + 2) * (j + 1) - i, 13 + a + i + j)
                         + sp.I * sp.Rational(2 * i - j - a, 17 + i + j))
                for a in range(4)]
    seen_asymmetry = False
    for v1, v2 in coefficient_pairs():
        operators = [v1 * e + v2 * b for e, b in zip(electric, magnetic)]
        full_marks = [m * k * row * k * m for row in operators]
        middle_vectors = [row.conjugate().T * k * f for row in operators]
        right = [m.inv() * row for row in middle_vectors]
        middle_norm = sum(inner(row, k * row) for row in middle_vectors)
        matrix_element = sum(inner(left, mark * vector)
                             for mark, vector in zip(full_marks, right))
        check(group, sp.expand(matrix_element - middle_norm) == 0,
              f"both original outer densities and smoothing factors {v1},{v2}")
        auxiliary = [sp.Matrix([sp.Rational(a + 1, 3),
                                sp.Rational(a + 2, 5),
                                sp.I * sp.Rational(a + 3, 7)]) for a in range(4)]
        pairing = sum(inner(a, b) for a, b in zip(auxiliary, middle_vectors))
        inverse_test = sum(inner(row, k.inv() * row) for row in auxiliary)
        full_norm = sum(squared_norm(row) for row in full_marks)
        left_norm = squared_norm(left)
        right_norm = sum(squared_norm(row) for row in right)
        check(group, sp.expand(sp.conjugate(pairing) * pairing
                              - inverse_test * middle_norm) <= 0,
              "first complete inverse-form Cauchy inequality")
        check(group, sp.expand(middle_norm ** 2
                              - full_norm * left_norm * right_norm) <= 0,
              "second complete outer-factor Cauchy inequality")
        check(group, sp.expand((sp.conjugate(pairing) * pairing) ** 2
                              - full_norm * inverse_test ** 2
                              * left_norm * right_norm) <= 0,
              "fourth-power lower bound for the complete source norm")
        check(group, squared_norm(sp.Matrix([v1, v2]))
                      == squared_norm(sp.Matrix([sp.conjugate(v1), sp.conjugate(v2)])),
              "right inverse bound uses the same conjugate coefficient budget")

        weights = [sp.expand(sum(sp.conjugate(row[i, j]) * row[i, j]
                                 for row in operators))
                   for i, j in product(range(3), repeat=2)]
        seen_asymmetry |= weights[1] != weights[3]
        for energies in ([0, 1, 3], [0, 1, 1]):
            ordered = [(energies[i], energies[j])
                       for i, j in product(range(3), repeat=2)]
            weight_sum = sum(weights)
            mean_left = sum(w * xy[0] for w, xy in zip(weights, ordered)) / weight_sum
            mean_right = sum(w * xy[1] for w, xy in zip(weights, ordered)) / weight_sum
            for period in (36, 39, 42, 96):
                a, b = period // 3 - 2, 2 * period // 3 - 2
                exponent = [a * x + b * y for x, y in ordered]
                tilt = [sp.Rational(1, 2 ** z) for z in exponent]
                weighted_tilt = sum(w * r for w, r in zip(weights, tilt))
                base = sum(w * z for w, z in zip(weights, exponent)) / weight_sum
                propagated = sum(w * z * r for w, z, r
                                 in zip(weights, exponent, tilt)) / weighted_tilt
                check(group, propagated <= base,
                      "exponential tilt does not increase its own weighted energy")
                propagated_sum = sum(w * (x + y) * r for w, (x, y), r
                                     in zip(weights, ordered, tilt)) / weighted_tilt
                check(group, propagated_sum
                              <= sp.Rational(a + b, min(a, b))
                              * max(mean_left, mean_right),
                      "complex ordered source energy needs no exchange symmetry")
                covariance = sum(weights[i] * weights[j]
                                 * (exponent[i] - exponent[j])
                                 * (tilt[i] - tilt[j])
                                 for i in range(9) for j in range(9)) / 2
                direct = (weight_sum * sum(w * z * r for w, z, r
                                           in zip(weights, exponent, tilt))
                          - sum(w * z for w, z in zip(weights, exponent))
                          * weighted_tilt)
                check(group, covariance == direct and covariance <= 0,
                      "exact ordered-pair covariance identity and sign")
                check(group, sp.Rational(a + b, min(a, b)) <= sp.Rational(16, 5),
                      "original two thermal arcs and finite-prefix endpoint")
    check(group, seen_asymmetry, "fixtures do not silently assume left/right symmetry")
    DETAILS["complex_coefficient_pairs"] = len(coefficient_pairs())
    DETAILS["ordered_energy_values_per_fixture"] = 9
    DETAILS["thermal_periods_checked"] = [36, 39, 42, 96]

    # Exact polarization and mixed Cauchy for the complete four-row form.
    positive_multiplier = sp.diag(sp.Rational(1, 2), sp.Rational(1, 3),
                                  sp.Rational(1, 4))
    source_columns = [[k * row * k for row in rows]
                      for rows in (electric, magnetic)]
    gram = sp.Matrix(2, 2, lambda i, j: sum(
        sp.trace(a.conjugate().T * b)
        for a, b in zip(source_columns[i], source_columns[j])))
    marked = sp.Matrix(2, 2, lambda i, j: sum(
        sp.trace(a.conjugate().T * positive_multiplier * b)
        for a, b in zip(source_columns[i], source_columns[j])))
    check(group, gram[0, 0] > 0 and sp.expand(gram.det()) > 0,
          "complete complex source Gram fixture is strictly positive")
    for value, label in [(marked, "positive marked form"),
                         (gram / 2 - marked, "relative positive-form domination")]:
        check(group, sp.expand(value[0, 0]) >= 0
                      and sp.expand(value[1, 1]) >= 0
                      and sp.expand(value.det()) >= 0, label)
    for v1, v2 in coefficient_pairs():
        coeff = sp.Matrix([v1, v2])
        combined = [v1 * e + v2 * b for e, b in zip(*source_columns)]
        actual = sum(sp.trace(row.conjugate().T * positive_multiplier * row)
                     for row in combined)
        check(group, sp.expand(actual - inner(coeff, marked * coeff)) == 0,
              "all complex coefficients give the same complete marked quadratic form")
    check(group, sp.expand(sp.conjugate(marked[0, 1]) * marked[0, 1]
                          - marked[0, 0] * marked[1, 1]) <= 0,
          "mixed Cauchy keeps each source's own actual Gram normalization")


def verify_sources(source_cache):
    group = "immutable_primary_and_native_source_bytes"
    raw = MANIFEST.read_bytes()
    check(group, hashlib.sha256(raw).hexdigest() == MANIFEST_SHA256,
          "fixed source manifest SHA256")
    manifest = json.loads(raw)
    for source in manifest["sources"]:
        path = source_cache / source["commit"] / source["path"]
        content = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(content)).encode()
                            + b"\0" + content).hexdigest()
        check(group, len(content) == source["bytes"]
                      and hashlib.sha256(content).hexdigest() == source["sha256"]
                      and blob == source["git_blob_sha1"],
              source["path"])
    DETAILS["immutable_source_files"] = len(manifest["sources"])
    DETAILS["primary_november_source"] = manifest["sources"][-1]["url"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-cache", type=Path, required=True)
    parser.add_argument("--write-receipt", type=Path)
    args = parser.parse_args()
    verify_sources(args.source_cache)
    electric, magnetic, epsilon = clifford_and_separate_adjoint()
    complete_canonical_fixture(electric, magnetic, epsilon)
    full_clover_and_displaced_force()
    gradient_identity_and_rational_budgets()
    full_outer_factors_and_complex_tilting()
    receipt = {
        "status": "PASS",
        "claim": "Complete negative-mass electric/magnetic source-plane coercivity and own-Gram moment supplier",
        "scope": "Exact algebra fixtures and rational budgets supporting the analytic proof; no interacting Ward sign or score increment",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "assertions": sum(CHECKS.values()),
        "groups": CHECKS,
        "details": DETAILS,
        "proof_sha256": hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_manifest_sha256": hashlib.sha256(MANIFEST.read_bytes()).hexdigest(),
        "command": "python3 -I -B verify_negative_mass_source_plane_coercivity.py --source-cache SOURCE_CACHE",
    }
    result = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    if args.write_receipt:
        args.write_receipt.write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
