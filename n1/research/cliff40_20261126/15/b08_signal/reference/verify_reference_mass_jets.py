#!/usr/bin/env python3
"""Exact algebra for the complete reference mass-series and Ward-pole proof.

The written proof supplies the all-period norm estimates. This verifier
retains all four spinor and three color coordinates in its matrix checks.
The nonzero-spatial rational fixture is an auxiliary continuous-angle
identity check, not a claim that those angles belong to a particular grid.
No interacting source estimate or original B08 trajectory is certified.
"""
from pathlib import Path
from itertools import combinations, product
import argparse
import hashlib
import json

import sympy as s

ROOT = Path(__file__).resolve().parent
COUNT = 0
DETAILS = {}


def checked(statement):
    global COUNT
    assert bool(statement)
    COUNT += 1


def zero(expression):
    checked(s.cancel(s.expand(expression)) == 0)


def matrix_zero(matrix):
    checked(all(s.cancel(s.expand(x)) == 0 for x in matrix))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def spin_data():
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    gamma = [s.diag(1, 1, -1, -1)]
    gamma += [s.BlockMatrix([[s.zeros(2), s.I * p],
                             [-s.I * p, s.zeros(2)]]).as_explicit()
              for p in pauli]
    planes = list(combinations(range(4), 2))
    chi = [gamma[i] * gamma[j] for i, j in planes]
    mixing = [gamma[j] if i == 0 else s.zeros(4) for i, j in planes]
    current = [p * gamma[0] for p in chi]
    return gamma, planes, [chi, mixing, current]


def source_checks():
    records = json.loads((ROOT / "source_registry.json").read_text())
    for record in records:
        data = (ROOT / record["file"]).read_bytes()
        checked(len(data) == record["bytes"])
        checked(hashlib.sha256(data).hexdigest() == record["sha256"])
        checked(hashlib.sha1(b"blob " + str(len(data)).encode()
                            + b"\0" + data).hexdigest() == record["git_blob"])
        checked(len(record["ref"]) == 40)
    DETAILS["pinned_source_blobs"] = len(records)


def clifford_and_dispersion():
    gamma, planes, sinks = spin_data()
    for i, j in product(range(4), repeat=2):
        matrix_zero(gamma[i] * gamma[j] + gamma[j] * gamma[i]
                    - 2 * int(i == j) * s.eye(4))
    for g in gamma:
        matrix_zero(g.H - g)
    for sink in sinks:
        for p in sink:
            if p != s.zeros(4):
                matrix_zero(p.H * p - s.eye(4))
    scalar, s1, s2, s3 = s.symbols("scalar s1 s2 s3", real=True)
    spatial = sum((v * g for v, g in zip((s1, s2, s3), gamma[1:])),
                  s.zeros(4))
    numerator = scalar * s.eye(4) + s.I * spatial
    matrix_zero(numerator.H * numerator
                - (scalar**2 + s1**2 + s2**2 + s3**2) * s.eye(4))
    matrix_zero(s.kronecker_product(s.eye(3), numerator).H
                * s.kronecker_product(s.eye(3), numerator)
                - (scalar**2 + s1**2 + s2**2 + s3**2) * s.eye(12))

    b, S2 = s.symbols("b S2", nonzero=True, real=True)
    cf = (b*b + 1 + S2) / (2*b)
    zero(cf*cf - 1 - (b-cf)**2 - S2)
    v = s.symbols("v0:4", real=True)
    # v_mu=1-cos(k_mu); sin(k_mu)^2=v_mu(2-v_mu).
    zero(sum(v)**2 + sum(x*(2-x) for x in v)
         - 2*sum(v) - 2*sum(v[i]*v[j]
                            for i in range(4) for j in range(i+1, 4)))

    mass = s.symbols("mass", real=True)
    w = sum(v[1:])
    spatial_squares = sum(x*(2-x) for x in v[1:])
    bf = 1 + mass + w
    cff = (bf*bf + 1 + spatial_squares)/(2*bf)
    cf0 = ((1+mass) + 1/(1+mass))/2
    zero(2*bf*(cff-cf0)
         - (2+(1+mass)-1/(1+mass))*w
         - 2*sum(v[i]*v[j] for i in range(1, 4)
                            for j in range(i+1, 4)))
    DETAILS["spinor_coordinates"] = 4
    DETAILS["color_coordinates"] = 3
    DETAILS["clover_planes"] = len(planes)
    DETAILS["clover_pairs_per_trace"] = len(planes)**2


def temporal_kernel(period, q, b, spatial_sines):
    gamma, _, _ = spin_data()
    if q == 1:
        checked(spatial_sines == [0, 0, 0] and b == 1)
        return [s.eye(4)/2] + [gamma[0]/2 for _ in range(period-1)]
    cf = (q + 1/q)/2
    sf = (1/q - q)/2
    checked(cf == (b*b + 1 + sum(v*v for v in spatial_sines))/(2*b))
    numerator = (b-cf)*s.eye(4)
    numerator += s.I * sum((v*g for v, g in zip(spatial_sines, gamma[1:])),
                           s.zeros(4))
    def U(t):
        return (q**t + q**(period-t))/(2*b*(1+q**period))
    def H(t):
        return (q**t - q**(period-t))/(2*b*sf*(1+q**period))
    return [s.eye(4)/(2*b) + H(0)*numerator] + [
        U(t)*gamma[0] + H(t)*numerator for t in range(1, period)]


def at(kernel, t):
    period = len(kernel)
    winding, residue = divmod(t, period)
    return (-1)**(winding % 2) * kernel[residue]


def convolution(first, second):
    period = len(first)
    return [sum((at(first, t-u)*second[u] for u in range(period)),
                s.zeros(4)).applyfunc(s.expand)
            for t in range(period)]


def dirac_action(kernel, b, spatial_sines):
    gamma, _, _ = spin_data()
    diagonal = b*s.eye(4) - s.I * sum(
        (v*g for v, g in zip(spatial_sines, gamma[1:])), s.zeros(4))
    return [(diagonal*at(kernel, t)
             - (s.eye(4)+gamma[0])*at(kernel, t-1)/2
             + (gamma[0]-s.eye(4))*at(kernel, t+1)/2).applyfunc(s.expand)
            for t in range(len(kernel))]


def contacts_and_mass_convolution():
    gamma, _, _ = spin_data()
    # First fixture has nonzero components along every spatial gamma.
    # b=1, sin(k_j)=2/3 gives cosh(omega_f)=5/3 and exp(-omega_f)=1/3.
    # Its angles are auxiliary; the two following fixtures are actual
    # spatial-zero modes of the original periodic lattice.
    fixtures = [
        (9, s.Rational(1, 3), s.Rational(1), [s.Rational(2, 3)]*3),
        (12, s.Rational(2592, 2593), s.Rational(2593, 2592), [0, 0, 0]),
        (9, s.Rational(1), s.Rational(1), [0, 0, 0]),
    ]
    inverse_checks = contact_checks = mass_checks = omitted_contact_failures = 0
    for period, q, b, spatial_sines in fixtures:
        kernel = temporal_kernel(period, q, b, spatial_sines)
        applied = dirac_action(kernel, b, spatial_sines)
        for t in range(period):
            target = s.eye(4) if t == 0 else s.zeros(4)
            matrix_zero(s.kronecker_product(s.eye(3), applied[t]-target))
            inverse_checks += 1

        if q == 1:
            cf = s.Integer(1)
            sf = s.Integer(0)
            numerator = s.zeros(4)
            U = lambda t: s.Rational(1, 2)
            H = lambda t: s.Rational(period-2*t, 4)
        else:
            cf = (q+1/q)/2
            sf = (1/q-q)/2
            numerator = (b-cf)*s.eye(4) + s.I*sum(
                (v*g for v, g in zip(spatial_sines, gamma[1:])), s.zeros(4))
            U = lambda t: (q**t+q**(period-t))/(2*b*(1+q**period))
            H = lambda t: (q**t-q**(period-t))/(2*b*sf*(1+q**period))
        separated = [s.zeros(4)] + [
            -sf*sf*H(t)*gamma[0]-U(t)*numerator
            for t in range(1, period)]
        expected_contact = [s.zeros(4) for _ in range(period)]
        expected_contact[0] = U(1)*gamma[0]
        expected_contact[1] = (gamma[0]-s.eye(4))/(4*b)
        expected_contact[-1] = -(gamma[0]+s.eye(4))/(4*b)
        true_difference = [(at(kernel, t+1)-at(kernel, t-1))/2
                           for t in range(period)]
        for t in range(period):
            matrix_zero(s.kronecker_product(
                s.eye(3), true_difference[t]-separated[t]-expected_contact[t]))
            contact_checks += 1
        for t in (0, 1, period-1):
            checked(expected_contact[t] != s.zeros(4))
            omitted_contact_failures += 1

        # Direct powers of the complete antiperiodic convolution inverse.
        coefficients = [kernel]
        for order in range(1, 4):
            coefficients.append([-v for v in convolution(kernel, coefficients[-1])])
            recurrence = dirac_action(coefficients[-1], b, spatial_sines)
            for t in range(period):
                matrix_zero(s.kronecker_product(
                    s.eye(3), recurrence[t]+coefficients[-2][t]))
                mass_checks += 1
            # Centered difference commutes with the full convolution, including
            # seam signs and the three contact sites.
            direct = [(at(coefficients[-1], t+1)
                       - at(coefficients[-1], t-1))/2 for t in range(period)]
            first_difference = convolution(true_difference, coefficients[-2])
            for t in range(period):
                matrix_zero(direct[t]+first_difference[t])
                mass_checks += 1

        # Independent direct mass differentiation of the zero-spatial rational
        # image formula, rather than reusing the inverse recurrence.
        if spatial_sines == [0, 0, 0]:
            mass_parameter = s.symbols("mass_parameter", nonzero=True)
            for t in range(period):
                if t == 0:
                    rational = ((mass_parameter**period-1)
                                /(2*mass_parameter*(mass_parameter**period+1))
                                *s.eye(4) + s.eye(4)/(2*mass_parameter))
                else:
                    scalar = (mass_parameter**(period-t-1)
                              - mass_parameter**(t-1))/(2*(mass_parameter**period+1))
                    temporal = (mass_parameter**(period-t-1)
                                + mass_parameter**(t-1))/(2*(mass_parameter**period+1))
                    rational = scalar*s.eye(4)+temporal*gamma[0]
                for order in range(4):
                    direct = rational.diff(mass_parameter, order).subs(
                        mass_parameter, b)/s.factorial(order)
                    matrix_zero(direct-coefficients[order][t])
                    mass_checks += 1

        # The circle metric used in the all-order norm proof is checked at
        # every ordered pair of time sites, including the seam.
        for t, u in product(range(period), repeat=2):
            distance_t = min(t, period-t)
            distance_u = min(u, period-u)
            difference = (t-u) % period
            checked(distance_t <= distance_u + min(difference, period-difference))

    DETAILS["full_12_coordinate_inverse_blocks"] = inverse_checks
    DETAILS["exact_temporal_contact_blocks"] = contact_checks
    DETAILS["mass_coefficient_identities_through_order_three"] = mass_checks
    DETAILS["nonzero_omitted_contact_errors"] = omitted_contact_failures
    DETAILS["auxiliary_nonzero_spatial_fixture"] = "b=1, all sin(k_j)=2/3, exp(-omega_f)=1/3"
    DETAILS["original_zero_spatial_mass_fixtures"] = ["N=12,m=1/2592", "N=9,m=0"]


def all_plane_poles_and_cancellation():
    gamma, planes, sinks = spin_data()
    E, B, scalar, temporal, central = s.symbols(
        "electric magnetic scalar temporal central", real=True)
    propagator = scalar*s.eye(4)+temporal*gamma[0]
    full12 = s.kronecker_product(s.eye(3), propagator)
    expected = [
        [12*(B-E)*scalar, 12*(E+B)*temporal],
        [12*E*temporal, -12*E*scalar],
        [12*(B-E)*temporal, 12*(E+B)*scalar],
    ]
    actual = []
    for kind, sink in enumerate(sinks):
        columns = []
        for trace in (s.eye(4), gamma[0]):
            total = 0
            # Divide the already color-traced covariance by three, and take
            # the trace over every one of the 12 color-spinor coordinates.
            for a in range(6):
                for b in range(6):
                    covariance = (-E if planes[a][0] == 0 else B)/3 if a == b else 0
                    total -= covariance*s.trace(
                        s.kronecker_product(s.eye(3), trace*sink[a])
                        *full12*s.kronecker_product(s.eye(3), sinks[0][b]))
            columns.append(s.expand(total))
        actual.append(columns)
        for column in range(2):
            zero(actual[kind][column]-expected[kind][column])

    # Generic electric/magnetic covariance proves the harmonic negative
    # control; no magnetic or electric plane is removed in the main check.
    substitute_difference = {scalar: -central*temporal, temporal: -central*scalar}
    c1, c2 = actual[0]
    tau1, tau2 = [v.subs(substitute_difference, simultaneous=True)
                  for v in actual[1]]
    s1, s2 = [v.subs(substitute_difference, simultaneous=True)
              for v in actual[2]]
    determinant = s.expand(c1*tau2-c2*tau1)
    numerator = s.expand(s2*tau1-s1*tau2)
    zero(determinant-288*E*B*central*scalar*temporal)
    zero(numerator-central*determinant)
    zero(determinant.subs({E: 3, B: 0}))
    checked(determinant.subs({E: 2, B: 1}) != 0)

    # Exact universal nearest-pole spinor residues. "sine" denotes the
    # positive exact sin(pi/N) factor; no numerical trigonometry is used.
    sine = s.symbols("sine", positive=True)
    replacements = {E: 2, B: 1, scalar: s.Rational(1, 2),
                    temporal: -s.I*s.sqrt(3)/2, central: s.I*sine}
    residues = [v.subs(replacements) for v in [c1, c2, tau1, tau2, s1, s2]]
    expected_residues = [-6, -18*s.I*s.sqrt(3), -12*s.I*sine,
                        12*s.sqrt(3)*sine, 6*s.I*sine, -18*s.sqrt(3)*sine]
    for actual_residue, expected_residue in zip(residues, expected_residues):
        zero(actual_residue-expected_residue)
    zero(determinant.subs(replacements)-144*s.sqrt(3)*sine)
    zero(numerator.subs(replacements)-144*s.I*s.sqrt(3)*sine**2)
    zero((numerator-central*determinant).subs(replacements))

    # Independent exact polynomial check of the finite-power residues at
    # roots of unity. The upper first root fixes the negative imaginary
    # sign of U's residue; the polynomial identities check its square and
    # the scalar value without floating point root approximations.
    x = s.symbols("x")
    periods = [9, 12, 15, 18, 24, 30, 42]
    for period in periods:
        t = period//3
        modulus = s.Poly(s.cyclotomic_poly(2*period, x), x, domain=s.QQ)
        def rem(expression):
            return s.rem(s.Poly(s.expand(expression), x, domain=s.QQ),
                         modulus).as_expr()
        inverse_t = x**(2*period-t)
        inverse_one = x**(2*period-1)
        ur = (inverse_t-x**t)/(2*period)
        fr = (inverse_t+x**t)/(2*period)
        checked(rem(x**period+1) == 0)
        checked(rem(fr-s.Rational(1, 2*period)) == 0)
        checked(rem(ur**2+s.Rational(3, 4*period**2)) == 0)
        checked(rem((x**(period-t-1)+x**(t-1))
                    -2*period*x**(period-1)*ur) == 0)
        checked(rem((x**(period-t-1)-x**(t-1))
                    -2*period*x**(period-1)*fr) == 0)
        kappa = (x-inverse_one)/2
        c1r, c2r = -12*fr, 36*ur
        t1r, t2r = -24*kappa*fr, 24*kappa*ur
        s1r, s2r = 12*kappa*fr, -36*kappa*ur
        dr = rem(c1r*t2r-c2r*t1r)
        nr = rem(s2r*t1r-s1r*t2r)
        checked(dr != 0)
        checked(rem(nr-kappa*dr) == 0)
    DETAILS["root_of_unity_periods"] = periods
    DETAILS["nearest_current_pole_residues"] = [str(v) for v in expected_residues]
    DETAILS["determinant_double_pole_coefficient_without_N_power"] = "144*sqrt(3)*sin(pi/N)"
    DETAILS["continued_Ward_value_at_upper_pole"] = "I*sin(pi/N)"
    DETAILS["harmonic_deletion_zero_double_pole_negative_control"] = True


def exact_majorants():
    # The full coefficient sum is geometric; the first contact coefficient
    # is absent at separated time, so that sum starts at order one.
    n, N = s.symbols("n N", integer=True, positive=True)
    checked(s.summation(s.Rational(1, 2)**n, (n, 0, s.oo)) == 2)
    checked(s.summation(20*(2*N)**(n-1)/(4*N)**n, (n, 1, s.oo)) == 10/N)
    checked(s.Rational(2592, 2591) < 2)
    # cosh(omega_f)<8 implies exp(omega_f/2)<4:
    checked((s.Integer(16)+s.Rational(1, 16))/2 > 8)

    x = s.symbols("x")
    generating = x/(1-x)
    moments = []
    for degree in range(1, 5):
        generating = s.factor(x*s.diff(generating, x))
        moments.append(generating.subs(x, s.Rational(2, 3)))
    checked(moments == [6, 30, 222, 2190])
    for radius in range(1, 7):
        count = sum(max(abs(a), abs(b), abs(c)) == radius
                    for a, b, c in product(range(-radius, radius+1), repeat=3))
        checked(count == 24*radius**2+2)
    checked(48*moments[2]+4*moments[0] == 10680)
    checked(96*moments[3]+8*moments[1] == 210480)

    for lhs, rhs in [
        (36*4*36*4, 20736),
        (36*4*36*16, 82944),
        (36*4*252*4, 145152),
        (36*4*252*10, 362880),
        (82944+27*145152, 4002048),
        (27*145152, 3919104),
        (144+20736*16*10680, 3543367824),
        (4002048*256*210480+362880*16*10680+360, 215703881073000),
        (3919104*16*10680+288, 669696491808),
    ]:
        checked(lhs == rhs)
    checked(3543367824 < 4*10**9)
    checked(215703881073000 < 3*10**14)
    checked(669696491808 < 3*10**14)
    checked(2*(4*10**9)*(3*10**14) < 3*10**24)
    checked(s.Rational(4*3*10**24, 1152) == s.Rational(10**24, 96))
    DETAILS["complete_mass_series_radius"] = "1/(4*N)"
    DETAILS["current_signal_series_constants"] = [4*10**9, 3*10**14]
    DETAILS["determinant_signal_series_constant"] = 3*10**24


def run():
    source_checks()
    clifford_and_dispersion()
    contacts_and_mass_convolution()
    all_plane_poles_and_cancellation()
    exact_majorants()
    return {
        "status": "PASS",
        "scope": "Complete fixed-period compact weak-coupling reference; B08 open, Wilson score 40.",
        "exact_checks": COUNT,
        "details": DETAILS,
        "sha256": {
            "proof": digest(ROOT/"reference_mass_jets.md"),
            "verifier": digest(Path(__file__)),
            "source_registry": digest(ROOT/"source_registry.json"),
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = run()
    certificate = ROOT/"reference_mass_jets_certificate.json"
    if args.check:
        if json.loads(certificate.read_text()) != result:
            raise SystemExit("Certificate mismatch: the proof, verifier, inputs or results changed.")
    else:
        certificate.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps(result, indent=2, sort_keys=True))

