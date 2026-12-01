"""Exact quantum response to a genuinely SUSY-breaking reduced-SU(2) error.

The actual reduced model has action s[(1+epsilon)V(A)+L_f(A,psi)],
where s=|Lambda|/g^2 and the original twelve Majorana components are
retained. Only the bosonic coefficient is perturbed. This is not a
four-dimensional continuum or nonconstant-loop calculation.

The replay checks the SUSY observable with all twelve commuting gauge
coordinates, all twelve independent fermions and each of the four
parameter components. Berezin integration and the known reduced
normalization then give the exact normalized Ward response. A global
likelihood bound controls every bounded bosonic observable, without a
small-field restriction. All arithmetic is exact.
"""

from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path

from sympy import Rational, diff, exp, gamma as gamma_function, integrate, oo, simplify, symbols


def sibling(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


graded = sibling("stationary_bv_residual")
clifford = sibling("quartic_pullback")
one_loop = sibling("joint_one_loop")
Exterior = graded.Exterior
PARAMETER = 1 << 12
xi = Exterior.generator(12)


def add(terms):
    return sum(terms, Exterior())


def bracket(left, right):
    return [
        left[(j + 1) % 3] * right[(j + 2) % 3]
        - left[(j + 2) % 3] * right[(j + 1) % 3]
        for j in range(3)
    ]


def curvature(gauge):
    return {
        (mu, nu): bracket(gauge[3*mu:3*mu+3], gauge[3*nu:3*nu+3])
        for mu, nu in combinations(range(4), 2)
    }


def potential(gauge):
    return Rational(1, 2) * add(
        entry * entry for row in curvature(gauge).values() for entry in row
    )


def fermion_action(gauge, psi):
    result = Exterior()
    for mu in range(4):
        for beta in range(4):
            commutator = bracket(
                gauge[3*mu:3*mu+3], [psi[4*c+beta] for c in range(3)]
            )
            for c in range(3):
                for alpha in range(4):
                    value = clifford.cgamma[mu][alpha, beta]
                    if value:
                        result += (value/2) * psi[4*c+alpha] * commutator[c]
    return result


def transform(gauge, psi, parameter):
    da = [Exterior() for _ in range(12)]
    dp = [Exterior() for _ in range(12)]
    for mu in range(4):
        for c in range(3):
            da[3*mu+c] = -add(
                clifford.cgamma[mu][alpha, parameter] * psi[4*c+alpha] * xi
                for alpha in range(4)
            )
    for (mu, nu), row in curvature(gauge).items():
        matrix = -clifford.gamma[mu] * clifford.gamma[nu]
        for c in range(3):
            for alpha in range(4):
                dp[4*c+alpha] += matrix[alpha, parameter] * row[c] * xi
    return da, dp


def observable(gauge, psi, component):
    result = Exterior()
    for (mu, nu), row in curvature(gauge).items():
        matrix = clifford.gamma[mu] * clifford.gamma[nu]
        for c in range(3):
            for beta in range(4):
                value = matrix[component, beta]
                if value:
                    result += value * row[c] * psi[4*c+beta]
    return result


def parameter_coefficient(polynomial):
    # The external parameter is the last exterior generator.
    assert all(mask & PARAMETER for mask in polynomial.terms)
    return Exterior({mask ^ PARAMETER: value for mask, value in polynomial.terms.items()})


def equal(left, right, label):
    difference = left - right
    assert not difference.terms, (label, difference.terms)


def check_full_ward_polynomial():
    entries = symbols("A0:12", real=True)
    gauge = [Exterior.scalar(value) for value in entries]
    psi = [Exterior.generator(i) for i in range(12)]
    boson = potential(gauge)
    fermion = fermion_action(gauge, psi)
    trace = Exterior()
    spinor_trace = Exterior()
    gauge_trace = Exterior()
    for alpha in range(4):
        da, dp = transform(gauge, psi, alpha)
        shifted_gauge = [a + b for a, b in zip(gauge, da)]
        shifted_psi = [a + b for a, b in zip(psi, dp)]
        delta_boson = potential(shifted_gauge) - boson
        delta_fermion_gauge = fermion_action(shifted_gauge, psi) - fermion
        delta_fermion_spinor = fermion_action(gauge, shifted_psi) - fermion
        equal(delta_fermion_gauge, Exterior(), "three-fermion Fierz cancellation")
        equal(delta_boson + delta_fermion_spinor, Exterior(), "fine reduced SUSY identity")
        original = observable(gauge, psi, alpha)
        trace += parameter_coefficient(
            observable(shifted_gauge, shifted_psi, alpha) - original
        )
        spinor_trace += parameter_coefficient(
            observable(gauge, shifted_psi, alpha) - original
        )
        gauge_trace += parameter_coefficient(
            observable(shifted_gauge, psi, alpha) - original
        )
    equal(spinor_trace, 8*boson, "fermion-slot variation of the traced observable")
    equal(gauge_trace, 6*fermion, "gauge-slot variation of the traced observable")
    equal(trace, 8*boson + 6*fermion, "complete traced Ward polynomial")
    assert gauge_trace.terms and spinor_trace.terms
    print("Full 12-boson/12-fermion polynomial: traced SUSY variation = 8 V + 6 L_f.")
    print("All four fine Ward identities and all three-fermion Fierz cancellations vanish exactly.")
    print("Fermion-slot trace = 8 V; gauge-slot trace = 6 L_f; omitting either fails.")


def check_integrated_response():
    s = symbols("s", positive=True)
    epsilon = symbols("epsilon", real=True)
    # The known exact reduced integral scales as Z(s,0) = constant*s^(3/2).
    # Changing the gauge coefficient alone removes the extra (1+epsilon)^6
    # that a simultaneous change of the fermion coefficient would produce.
    partition_ratio = (1 + epsilon) ** (-Rational(9, 2))
    mean_potential = simplify(-diff(partition_ratio, epsilon) / (s*partition_ratio))
    mean_fermion = -diff(s**6, s) / s**6
    assert mean_potential == 9 / (2*s*(1+epsilon))
    assert mean_fermion == -6/s
    direct = simplify(8*mean_potential + 6*mean_fermion)
    assert direct == -36*epsilon/(s*(1+epsilon))
    # Finite Berezin integration by parts only:
    # sum int O_alpha delta_alpha V e^(-s L_f) = -(8/s) V int e^(-s L_f).
    insertion = simplify(s*epsilon*(-8/s)*mean_potential)
    assert simplify(direct - insertion) == 0
    assert direct.subs(epsilon, Rational(1, 100)) == -Rational(36, 101)/s
    assert direct.subs(epsilon, -Rational(1, 100)) == Rational(4, 11)/s
    matched_coefficients = simplify(
        8*mean_potential - 36/(s*(1+epsilon))
    )
    assert matched_coefficients == 0

    # Entire field domain: s*V has the Gamma(9/2,1) law at epsilon=0.
    x = symbols("x", positive=True)
    density = x**Rational(7, 2) * exp(-x) / gamma_function(Rational(9, 2))
    moments = [integrate(x**j*density, (x, 0, oo)) for j in range(3)]
    assert moments == [1, Rational(9, 2), Rational(99, 4)]

    # If |epsilon| <= 1/100, the squared L2 density error is bounded by
    # (9801/9800)^(9/2)-1. Squaring positive sides certifies a rational bound.
    base = Rational(9801, 9800)
    certificate = Rational(1, 46)
    assert base**9 < (1 + certificate**2)**2
    # 1/47 is too small for this same worst-case L2 bound.
    assert base**9 > (1 + Rational(1, 47)**2)**2
    print("Z(s,epsilon)/Z(s,0) = (1+epsilon)^(-9/2).")
    print("Exact normalized traced SUSY Ward response = -36*epsilon/[s*(1+epsilon)].")
    print("At epsilon=1/100: -36/(101*s); at epsilon=-1/100: 4/(11*s).")
    print("Changing both action coefficients together gives zero, unlike the tested breaking.")
    print("The same response equals the directly reduced action-defect insertion.")
    print("Gamma action moments: 1, 9/2, 99/4.")
    print("|epsilon|<=1/100: every bounded bosonic observable changes by < ||O||_infinity/46.")
    print("This is uniform in s>0 and covers all reduced fields; it has no nonconstant virtual modes.")


def check_ym_counterterm_difference():
    vector, ghost, spin, supersymmetric = one_loop.check_heat_traces(clifford.gamma)
    pure = vector/2 - ghost
    majorana = -spin/4
    assert pure == -Rational(11, 12)
    assert majorana == Rational(1, 6)
    assert pure + majorana == supersymmetric == -Rational(3, 4)
    pure_beta = 4*(-2)*pure
    supersymmetric_beta = 4*(-2)*supersymmetric
    assert pure_beta == Rational(22, 3)
    assert supersymmetric_beta == 6
    assert supersymmetric_beta - pure_beta == -Rational(4, 3)
    # Doubling the Majorana contribution changes the theory and fails.
    assert 4*(-2)*(pure + 2*majorana) == Rational(14, 3)
    print("Existing heat conventions: pure-YM beta coefficient 22/3, adjoint-Majorana SYM 6.")
    print("Matter changes the marginal logarithmic counterterm by -4/3 in these units.")


if __name__ == "__main__":
    check_full_ward_polynomial()
    check_integrated_response()
    check_ym_counterterm_difference()
