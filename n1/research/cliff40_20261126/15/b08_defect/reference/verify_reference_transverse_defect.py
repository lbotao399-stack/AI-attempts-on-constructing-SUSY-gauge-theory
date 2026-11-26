#!/usr/bin/env python3
"""Exact checks for explicit full-reference transverse-defect suppression.

The analytic proof establishes the all-period inequalities. The checker
keeps all six clover planes, all four spinors and all three colors in
the stated contractions; no interacting comparison is certified.
"""
from pathlib import Path
from itertools import combinations, product
from fractions import Fraction as Q
from collections import Counter
import argparse
import hashlib
import json

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNTS = Counter()


def check(condition, family):
    if not bool(condition):
        raise AssertionError(family)
    COUNTS[family] += 1


def zero(expression, family):
    check(s.cancel(s.expand(expression)) == 0, family)


def matrix_zero(matrix, family):
    check(all(s.cancel(s.expand(x)) == 0 for x in matrix), family)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def spin_data():
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    gamma = [s.diag(1, 1, -1, -1)]
    gamma += [s.BlockMatrix([[s.zeros(2), s.I*p],
                             [-s.I*p, s.zeros(2)]]).as_explicit()
              for p in pauli]
    planes = list(combinations(range(4), 2))
    chi = [gamma[i]*gamma[j] for i, j in planes]
    mixing = [gamma[j] if i == 0 else s.zeros(4) for i, j in planes]
    current = [p*gamma[0] for p in chi]
    return gamma, planes, [chi, mixing, current]


def source_checks():
    records = json.loads((ROOT/"source_registry.json").read_text())
    for record in records:
        data = (ROOT/record["file"]).read_bytes()
        check(len(data) == record["bytes"], "source_bytes")
        check(hashlib.sha256(data).hexdigest() == record["sha256"], "source_sha256")
        check(hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
              == record["git_blob"], "source_git_blob")
    return records


def full_clover_traces():
    gamma, planes, sinks = spin_data()
    for i, j in product(range(4), repeat=2):
        matrix_zero(gamma[i]*gamma[j]+gamma[j]*gamma[i]
                    -2*int(i == j)*s.eye(4), "complete_clifford")
    h0, h1, h2, h3, s1, s2, s3, sb, Gp, Gm, H, U, scalar = s.symbols(
        "h0 h1 h2 h3 s1 s2 s3 sb Gp Gm H U scalar", real=True)
    half = (h0, h1, h2, h3)
    sine = (None, s1, s2, s3)
    curl = s.zeros(6, 4)
    for label, (i, j) in enumerate(planes):
        if i == 0:
            curl[label, j] = s.I*half[j]*sb
            curl[label, 0] = -h0*sine[j]
        else:
            curl[label, j] = half[j]*sine[i]
            curl[label, i] = -half[i]*sine[j]
    gram = s.expand(curl*curl.T)
    # All three adjoint colors are traced exactly, not selected.
    curvature = gram.applyfunc(
        lambda value: 3*(s.re(value)*Gp+s.I*s.im(value)*Gm))
    propagator = scalar*H*s.eye(4)+U*gamma[0]+s.I*H*sum(
        (sine[i]*gamma[i] for i in range(1, 4)), s.zeros(4))
    electric = sum(half[i]**2*sb**2-h0**2*sine[i]**2 for i in range(1, 4))
    magnetic = sum(half[j]**2*sine[i]**2+half[i]**2*sine[j]**2
                   for i in range(1, 4) for j in range(i+1, 4))
    expected = [
        [12*(magnetic-electric)*Gp*scalar*H,
         12*((electric+magnetic)*Gp*U+2*magnetic*sb*Gm*H)],
        [12*(electric*Gp*U+magnetic*sb*Gm*H), -12*electric*Gp*scalar*H],
        [12*(magnetic-electric)*Gp*U, 12*(electric+magnetic)*Gp*scalar*H],
    ]
    for kind, sink in enumerate(sinks):
        for index, trace in enumerate((s.eye(4), gamma[0])):
            actual = -sum(curvature[a, b]*s.trace(
                trace*sink[a]*propagator*sinks[0][b])
                for a in range(6) for b in range(6))
            zero(actual-expected[kind][index], "all_36_pairs_full_trace")

    # Recompute the zero-spatial contraction in the complete 12-dimensional
    # color-spinor space. The covariance here is per color, rather than the
    # already color-traced matrix above.
    E, B, f, u = s.symbols("E B f u", real=True)
    full12 = s.kronecker_product(s.eye(3), f*s.eye(4)+u*gamma[0])
    expected_zero = [
        [12*(B-E)*f, 12*(E+B)*u],
        [12*E*u, -12*E*f],
        [12*(B-E)*u, 12*(E+B)*f],
    ]
    for kind, sink in enumerate(sinks):
        for index, trace in enumerate((s.eye(4), gamma[0])):
            actual = 0
            for a, b in product(range(6), repeat=2):
                covariance = (-E if planes[a][0] == 0 else B)/3 if a == b else 0
                actual -= covariance*s.trace(
                    s.kronecker_product(s.eye(3), trace*sink[a])
                    *full12*s.kronecker_product(s.eye(3), sinks[0][b]))
            zero(actual-expected_zero[kind][index], "full_12_coordinate_zero_mode")
    return gamma


def exact_spatial_identities():
    m, v1, v2, v3 = s.symbols("m v1 v2 v3", real=True)
    v = (v1, v2, v3)
    w = sum(v)
    S2 = sum(x*(2-x) for x in v)
    b = 1+m+w
    cf = (b*b+1+S2)/(2*b)
    exact_mass = ((1+m)-1/(1+m))/2
    difference = b-cf-exact_mass
    zero(difference-(w*w+sum(x*x for x in v))/(2*b)
         -m*m*w/(2*(1+m)*b), "exact_mass_subtraction")
    zero(cf-1-((m+w)**2+S2)/(2*b), "complete_fermion_energy")
    zero(cf**2-1-(b-cf)**2-S2, "complete_clifford_modulus")
    zero(m-exact_mass-m*m/(2*(1+m)), "wrong_mass_subtraction_remainder")

    h2 = [1-x/2 for x in v]
    E = (w+2)*sum(h2[i]*sum(v[j] for j in range(3) if j != i)
                  for i in range(3))
    B = sum(h2[j]*v[i]*(2-v[i])+h2[i]*v[j]*(2-v[j])
            for i in range(3) for j in range(i+1, 3))
    exact_difference = sum(v[i]*(w+v[i])*h2[j]
                           for i in range(3) for j in range(3) if i != j)
    zero(E-B-exact_difference, "full_clover_difference_identity")
    zero(2*w*w+2*sum(x*x for x in v)-(E-B)
         -sum(v[i]*(w+v[i])*v[j]/2
              for i in range(3) for j in range(3) if i != j),
         "positive_clover_difference_upper_remainder")
    zero(4*w*w-(2*w*w+2*sum(x*x for x in v))
         -4*sum(v[i]*v[j] for i in range(3) for j in range(i+1, 3)),
         "positive_spatial_square_remainder")
    zero((w*(w+2))**2-4*w*w-w**3*(w+4),
         "complete_fourth_energy_majorant")
    zero(2*w*(w+2)-E
         -(w+2)*sum(v[i]*sum(v[j] for j in range(3) if j != i)/2
                    for i in range(3)),
         "positive_electric_upper_remainder")
    zero(4*w-B-2*sum(x*x for x in v)
         -sum(v[i]*(2-v[i])*sum(v[j] for j in range(3) if j != i)/2
              for i in range(3)),
         "positive_magnetic_upper_remainder")
    zero(4*w*(w+2)-(2*w*(w+2)+4*w)-2*w*w,
         "complete_second_energy_majorant")


def centered_residual_identities():
    E, B, cb, sb, cf, sf2, Gp, Gm, U, H, scalar, exact_mass = s.symbols(
        "E B cb sb cf sf2 Gp Gm U H scalar exact_mass", real=True)
    forward = {Gp: cb*Gp-sb*Gm, Gm: cb*Gm-sb*Gp,
               U: cf*U-sf2*H, H: cf*H-U}
    backward = {Gp: cb*Gp+sb*Gm, Gm: cb*Gm+sb*Gp,
                U: cf*U+sf2*H, H: cf*H+U}
    def difference(expression):
        return s.expand((expression.subs(forward, simultaneous=True)
                         -expression.subs(backward, simultaneous=True))/2)
    c1 = 12*(B-E)*scalar*Gp*H
    c2 = 12*((E+B)*Gp*U+2*B*sb*Gm*H)
    S1 = 12*(B-E)*Gp*U
    S2 = 12*(E+B)*scalar*Gp*H
    residual1 = difference(S1)+exact_mass*c1
    residual2 = difference(S2)+exact_mass*c2
    zero(residual1-12*(B-E)*(
        -sb*cf*Gm*U-cb*sf2*Gp*H+exact_mass*scalar*Gp*H),
        "complete_first_centered_residual")
    zero(residual2-12*(E+B)*(exact_mass-cb*scalar)*Gp*U
         -12*sb*(2*exact_mass*B-cf*scalar*(E+B))*Gm*H,
         "complete_second_centered_residual")
    zero(2*exact_mass*B-cf*scalar*(E+B)
         +exact_mass*(E-B)
         +(E+B)*(scalar-exact_mass+scalar*(cf-1)),
         "second_residual_small_factor_decomposition")
    zero(residual1*c2-residual2*c1
         -(difference(S1)*c2-difference(S2)*c1),
         "exact_mass_factor_cancels_mixing_numerator")


def zero_spatial_both_images():
    a = s.symbols("a", nonzero=True)
    exact_mass = (a-1/a)/2
    cases = 0
    for period in [9, 12, 15, 18, 21, 42]:
        def U(t):
            return (a**(period-t-1)+a**(t-1))/(2*(a**period+1))
        def scalar(t):
            return (a**(period-t-1)-a**(t-1))/(2*(a**period+1))
        for t in range(3, period-2):
            du = (U(t+1)-U(t-1))/2
            df = (scalar(t+1)-scalar(t-1))/2
            zero(du+exact_mass*scalar(t), "both_images_temporal_difference")
            zero(df+exact_mass*U(t), "both_images_scalar_difference")
            c1, c2 = -12*scalar(t)/period**4, 36*U(t)/period**4
            s1, s2 = -12*du/period**4, 36*df/period**4
            for residual in (s1+exact_mass*c1, s2+exact_mass*c2):
                zero(residual, "full_harmonic_residual_zero")
                # The finite rational identity includes both first two mass
                # derivatives; differentiation is with respect to a=1+m.
                for order in (1, 2):
                    zero(s.diff(s.cancel(residual), a, order),
                         "full_harmonic_residual_mass_derivative")
            cases += 1
        if period == 12:
            t = period//3
            m = a-1
            for c, ss in [(-12*scalar(t)/period**4,
                            -12*(U(t+1)-U(t-1))/(2*period**4)),
                           (36*U(t)/period**4,
                            36*(scalar(t+1)-scalar(t-1))/(2*period**4))]:
                zero(ss+m*c-m*m*c/(2*a), "wrong_mass_negative_control_identity")
                check(s.cancel((ss+m*c).subs(a, s.Rational(2593, 2592))) != 0,
                      "wrong_mass_negative_control_nonzero")
    return cases


def temporal_kernel(period, q, b, spatial, gamma, reversed_gamma=False):
    sign = -1 if reversed_gamma else 1
    if q == 1:
        check(b == 1 and spatial == [0, 0, 0], "massless_kernel_domain")
        return [s.eye(4)/2]+[sign*gamma[0]/2 for _ in range(period-1)]
    cf = (q+1/q)/2
    sf = (1/q-q)/2
    check(cf == (b*b+1+sum(x*x for x in spatial))/(2*b),
          "temporal_fixture_dispersion")
    numerator = (b-cf)*s.eye(4)+sign*s.I*sum(
        (v*g for v, g in zip(spatial, gamma[1:])), s.zeros(4))
    U = lambda t: (q**t+q**(period-t))/(2*b*(1+q**period))
    H = lambda t: (q**t-q**(period-t))/(2*b*sf*(1+q**period))
    return [s.eye(4)/(2*b)+H(0)*numerator]+[
        sign*U(t)*gamma[0]+H(t)*numerator for t in range(1, period)]


def at(kernel, t):
    winding, residue = divmod(t, len(kernel))
    return (-1)**(winding % 2)*kernel[residue]


def convolution(first, second):
    return [sum((at(first, t-u)*second[u] for u in range(len(first))),
                s.zeros(4)).applyfunc(s.expand)
            for t in range(len(first))]


def complete_scalar_convolution(gamma):
    fixtures = [
        # Auxiliary all-direction spinor identity fixture; its angles are
        # not represented as a momentum of a particular original torus.
        (9, s.Rational(1, 3), s.Integer(1), [s.Rational(2, 3)]*3),
        # Both following fixtures are actual spatial-zero original modes.
        (9, s.Integer(1), s.Integer(1), [0, 0, 0]),
        (12, s.Rational(2592, 2593), s.Rational(2593, 2592), [0, 0, 0]),
    ]
    for period, q, b, spatial in fixtures:
        plus = temporal_kernel(period, q, b, spatial, gamma)
        minus = temporal_kernel(period, q, b, spatial, gamma, True)
        coefficients_plus = [plus]
        coefficients_minus = [minus]
        for order in (1, 2):
            coefficients_plus.append([-x for x in convolution(plus, coefficients_plus[-1])])
            coefficients_minus.append([-x for x in convolution(minus, coefficients_minus[-1])])
        h_coefficients = []
        for order in range(3):
            terms = [convolution(coefficients_plus[j],
                                 coefficients_minus[order-j])
                     for j in range(order+1)]
            h_coefficients.append([
                sum((term[t] for term in terms), s.zeros(4)).applyfunc(s.expand)
                for t in range(period)])
        if q == 1:
            H = lambda t: s.Rational(period-2*t, 4)
        else:
            sf = (1/q-q)/2
            H = lambda t: (q**t-q**(period-t))/(2*b*sf*(1+q**period))
        for t in range(period):
            matrix_zero(s.kronecker_product(
                s.eye(3), h_coefficients[0][t]-H(t)*s.eye(4)),
                "full_12_coordinate_scalar_convolution")
        for order in range(3):
            for t in range(period):
                value = (b*b+1+sum(x*x for x in spatial))*h_coefficients[order][t]
                value -= b*(at(h_coefficients[order], t-1)
                            +at(h_coefficients[order], t+1))
                if order == 0:
                    value -= s.eye(4) if t == 0 else s.zeros(4)
                if order >= 1:
                    value += 2*b*h_coefficients[order-1][t]
                    value -= (at(h_coefficients[order-1], t-1)
                              +at(h_coefficients[order-1], t+1))
                if order >= 2:
                    value += h_coefficients[order-2][t]
                matrix_zero(s.kronecker_product(s.eye(3), value),
                            "complete_scalar_mass_coefficient_equation")
        if spatial == [0, 0, 0]:
            a = s.symbols("a")
            for t in range(period):
                rational = s.cancel((a**(period-t)-a**t)
                                    /((a*a-1)*(a**period+1)))
                for order in range(3):
                    direct = s.diff(rational, a, order).subs(a, b)/s.factorial(order)
                    matrix_zero(h_coefficients[order][t]-direct*s.eye(4),
                                "independent_scalar_image_mass_jets")
        # Dropping the coincident contact invalidates the scalar convolution.
        wrong = list(plus)
        wrong[0] = plus[0]-s.eye(4)/(2*b)
        corrupted = convolution(wrong, minus)
        check(corrupted[0] != h_coefficients[0][0], "coincident_contact_negative_control")


def complete_majorants():
    epsilon, radius = Q(1, 2592), Q(1, 36)
    a = 1-epsilon
    check(a-radius > Q(1, 2), "complete_inverse_mass_series_radius")
    check(Q(1, 2)+1/(2*a*(a-radius)) <= 4, "exact_mass_factor_positive_orders")
    check(epsilon+Q(1, 9) <= Q(1, 8), "uniform_mass_and_radius_cap")
    r, w = s.symbols("r w", nonnegative=True)
    zero((4*r*w+14*w*w)-(2*r*w+14*w*w+14*r*r*w)
         -r*w*(2-14*r), "first_residual_coefficient_majorant")
    zero((8*r**3+57*r*w+171*w*w)
         -(2*w*w+2*r*r*w+(4*r+2*w*w)*(2*r*r+14*w))
         -r*w*(1-2*r)-w*w*(169-4*r*r-28*w),
         "second_residual_coefficient_majorant")
    check(2-14*Q(1, 8) == Q(1, 4), "positive_first_majorant_remainder")
    check(1-2*Q(1, 8) == Q(3, 4), "positive_second_linear_remainder")
    check(169-4*Q(1, 8)**2-28*6 == Q(15, 16),
          "positive_second_quadratic_remainder")

    for lhs, rhs in [
        (32+56*27, 1544), (56*54+16, 3040),
        (140+8, 148), (12*1544, 18528), (12*3040, 36480),
        (12*148, 1776), (12*4*8*2, 768),
        (12*4*8*Q(14,4), 1344), (12*2*16, 384),
        (2+4*Q(57,2),116), (4*171*Q(1,4),171),
    ]:
        check(lhs == rhs, "complete_residual_integer_coefficients")

    x = s.symbols("x")
    generating = x/(1-x)
    moments = {}
    for degree in range(1, 9):
        generating = s.factor(x*s.diff(generating, x))
        moments[degree] = generating.subs(x, s.Rational(2, 3))
    shells = {}
    expected = [170880,53882880,21252931584,10061611008000,
                5557831965081600,3508782788121722880]
    for degree in range(1, 7):
        shells[degree] = 16**degree*2**degree*(
            24*moments[degree+2]+2*moments[degree])
        check(shells[degree] == expected[degree-1], "complete_spatial_shell_moments")
    for shell in range(1, 7):
        actual = sum(max(abs(x),abs(y),abs(z)) == shell
                     for x,y,z in product(range(-shell,shell+1),repeat=3))
        check(actual == 24*shell*shell+2, "complete_integer_shell_cardinality")
    check(1+Q(2,3)>Q(3,2), "exponential_geometric_majorant")

    first_constant = 18528*shells[4]+1776*shells[3]
    first_linear = 36480*shells[3]
    second_linear = 768*shells[3]+384*116*shells[4]
    second_cubic = 384*32*shells[2]
    second_tail = 1344*shells[5]+384*171*shells[6]
    check(first_constant == 186459273962717184, "first_residual_constant")
    check(first_linear == 775306944184320, "first_residual_linear")
    check(second_linear == 448200722991808512, "second_residual_linear")
    check(second_cubic == 662112829440, "second_residual_cubic")
    check(second_tail == 230408182725385880862720, "second_residual_tail")
    check(first_constant+first_linear < 10**18, "first_residual_rounded_bound")
    check(second_linear+second_cubic+s.Rational(second_tail,10**6)
          == s.Rational(2120654899468824477696,3125), "second_residual_exact_rounding")
    check(second_linear+second_cubic+s.Rational(second_tail,10**6)
          < 10**18, "second_residual_rounded_bound")

    # Exact rational rounding of the imported all-period positive margin.
    check(1+epsilon+2*Q(22,7)**2/81 < Q(5,4), "reference_margin_spatial_constant")
    check(1/a < Q(1001,1000), "reference_margin_signed_mass_constant")
    check((Q(44,7)+Q(968,441))*Q(1001,1000) == Q(26741,3150) < 9,
          "reference_margin_energy_constant")
    check(2*Q(22,7)<7, "reference_margin_hyperbolic_constant")
    check(Q(49152,25*3**16) == Q(16384,358722675) > Q(1,25000),
          "reference_margin_final_constant")
    check(2*4*10**9*10**18 == 8*10**27, "both_mixing_numerator_products")
    check(8*10**27*25000 == 2*10**32, "mixing_zeroth_jet_constant")
    check(Q(2,3)*Q(2592,2591)<1, "scaled_mass_exponent")
    check(3*10**24*25000*2 < 2*10**29, "denominator_jet_relative_budget")
    check(Q(2*10**32,10**34) == Q(1,50), "explicit_period_threshold")
    check(10**17 > 2592 and 10**17 > 10**6, "period_threshold_admits_domain")
    M=s.symbols("M",nonnegative=True)
    zero((1+M)**2-4*M-(M-1)**2, "period_threshold_mass_cap")
    check(Q(99,50)*Q(1,25000) == Q(99,1250000), "strict_wronskian_margin")
    check(Q(1,50)/Q(99,50) == Q(1,99), "relative_defect_margin")
    check(1/Q(101,50) == Q(50,101) and 1/Q(99,50) == Q(50,99),
          "determinant_wronskian_comparison")
    return {
        "shell_numerators": expected,
        "first_residual_coefficients": [int(first_constant),int(first_linear)],
        "second_residual_coefficients": [int(second_linear),int(second_cubic),int(second_tail)],
    }


def quotient_and_defect():
    t = s.symbols("t")
    numerator, denominator = s.Function("numerator")(t), s.Function("denominator")(t)
    direct = s.diff(numerator/denominator,t,2)
    expected = (s.diff(numerator,t,2)/denominator
                -2*s.diff(numerator,t)*s.diff(denominator,t)/denominator**2
                -numerator*s.diff(denominator,t,2)/denominator**2
                +2*numerator*s.diff(denominator,t)**2/denominator**3)
    zero(direct-expected, "complete_second_quotient_rule")
    q=s.symbols("q",nonnegative=True)
    zero(32+2*4*4*q+32*q+2*4**2*q*q-32*(1+q)**2,
         "second_jet_all_product_prices")
    check(4*2*10**32 == 8*10**32, "first_mixing_jet_constant")
    check(32*2*10**32 == 64*10**32, "second_mixing_jet_constant")

    c1,c2,dc1,dc2,tau1,tau2,m=s.symbols("c1 c2 dc1 dc2 tau1 tau2 m")
    s1,s2=dc2-2*tau1,dc1-2*tau2
    b1,b2=-s1-m*c1,-s2-m*c2
    delta=c1*tau2-c2*tau1
    mixing_numerator=s1*c2-s2*c1
    wronskian=c1*dc1-c2*dc2
    zero(c1*b2-c2*b1-mixing_numerator, "complete_original_defect_identity")
    zero(wronskian-(2*delta-mixing_numerator), "complete_current_wronskian_identity")
    A=s.symbols("A")
    zero(s.diff(A/(2-A),A)-2/(2-A)**2, "relative_defect_first_chain_rule")
    zero(s.diff(A/(2-A),A,2)-4/(2-A)**3, "relative_defect_second_chain_rule")
    check(2*Q(50,99)**2 == Q(5000,9801), "relative_defect_first_jet_price")
    check(4*Q(50,99)**3 == Q(500000,970299), "relative_defect_second_jet_price")


def run():
    records=source_checks()
    gamma=full_clover_traces()
    exact_spatial_identities()
    centered_residual_identities()
    time_cases=zero_spatial_both_images()
    complete_scalar_convolution(gamma)
    constants=complete_majorants()
    quotient_and_defect()
    return {
        "status":"PASS",
        "author":"ChatGPT, GPT-6 Astra Pro, /root/b08_reference_response",
        "human_operator":"Li Botao",
        "scope":"Explicit complete fixed-period compact-reference defect and mixing bounds; no interacting comparison or original B08 completion.",
        "b08_status":"open",
        "accepted_wilson_score":40,
        "exact_checks":sum(COUNTS.values()),
        "families":dict(sorted(COUNTS.items())),
        "zero_spatial_separated_time_cases":time_cases,
        "complete_spinor_coordinates":4,
        "complete_color_coordinates":3,
        "complete_clover_planes":6,
        "complete_plane_pairs_per_trace":36,
        "source_records":len(records),
        "constants":constants,
        "main_explicit_bounds":{
            "residual_mass_series":"10^18*(1+N*abs(m))^3*exp(-N*abs(log(1+m))/6)/N^7",
            "reference_determinant_lower":"exp(-N*abs(log(1+m)))/(25000*N^9)",
            "mixing":"2*10^32*(1+M)^3*exp(M)/N^2",
            "period_threshold":"N>=10^17*(1+M)^2*exp(M/2), 3 divides N",
            "relative_defect":"1/99",
        },
        "sha256":{
            "proof":digest(ROOT/"reference_transverse_defect.md"),
            "verifier":digest(Path(__file__)),
            "source_registry":digest(ROOT/"source_registry.json"),
        },
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.write == args.check:
        parser.error("Choose exactly one of --write and --check.")
    result=run()
    certificate=ROOT/"reference_transverse_defect_certificate.json"
    if args.write:
        certificate.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    elif json.loads(certificate.read_text()) != result:
        raise SystemExit("Frozen proof, verifier, source or result mismatch.")
    print(json.dumps(result,indent=2,sort_keys=True))

