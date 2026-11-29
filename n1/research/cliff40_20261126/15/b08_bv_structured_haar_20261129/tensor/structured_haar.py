"""Exact local SU(2) contractions; the finite fixture is only a method check.

All fermionic coordinates of the 12-coordinate Wilson fine block survive in
the complete source polynomial.  The local source-row fixture uses four
spinor outputs and the original two trace functionals.  Its assigned clover
holonomies are auxiliary boundary data, not the original separated lattice.
"""

from functools import lru_cache
from itertools import combinations
from math import factorial

import sympy as sp
from sympy.polys.domains import QQ_I
from sympy.polys.rings import ring


QUATERNION = sp.symbols("q0:4", real=True)
RING, *GENERATORS = ring(QUATERNION, QQ_I)
RELATION = sum((item * item for item in GENERATORS), RING.zero) - 1


def sphere(polynomial):
    """Exact remainder modulo the defining unit-quaternion identity."""
    return polynomial.rem(RELATION)


def polynomial(expression):
    return sphere(RING.from_expr(sp.expand(expression)))


def conjugate(polynomial_value):
    return RING.from_dict({powers: QQ_I.from_sympy(sp.conjugate(QQ_I.to_sympy(value)))
                           for powers, value in polynomial_value.items()})


def differentiate_link(polynomial_value, direction=2):
    """Original left derivative: dU/de = (-i sigma_direction/2) U."""
    q0, q1, q2, q3 = GENERATORS
    spatial = [q1, q2, q3]
    velocity = [spatial[direction] / 2]
    for component in range(3):
        entry = -q0 / 2 if component == direction else RING.zero
        for other in range(3):
            entry += sp.LeviCivita(direction, other, component) * spatial[other] / 2
        velocity.append(entry)
    return sphere(sum((velocity[index] * polynomial_value.diff(GENERATORS[index])
                       for index in range(4)), RING.zero))


@lru_cache(None)
def haar_monomial(powers):
    """Normalized S^3 Haar moment, exact rational; odd powers vanish."""
    if any(power % 2 for power in powers):
        return sp.S.Zero
    halves = [power // 2 for power in powers]
    total = sum(halves)
    numerator = sp.prod(factorial(2 * half) for half in halves)
    denominator = 4 ** total * factorial(total + 1) * sp.prod(factorial(half) for half in halves)
    return sp.Rational(numerator, denominator)


def haar(polynomial_value):
    return sum((QQ_I.to_sympy(value) * haar_monomial(powers)
                for powers, value in polynomial_value.items()), sp.S.Zero)


def haar_pair(first, second):
    return haar(first * conjugate(second))


def clifford_data():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    zero = sp.zeros(2)
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero.row_join(sp.I * item).col_join((-sp.I * item).row_join(zero))
        for item in pauli]
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    return pauli, gamma, charge


@lru_cache(None)
def fixture_data():
    """Complete fine Pfaffian/minors with one Haar link, two fixed links."""
    pauli, gamma, spin_charge = clifford_data()
    unitary = QUATERNION[0] * sp.eye(2) + sp.I * sum(
        (QUATERNION[index + 1] * pauli[index] for index in range(3)), sp.zeros(2))
    rotation = sp.Matrix(3, 3, lambda a, b:
                         sp.expand(sp.trace(pauli[a] * unitary * pauli[b] * unitary.H) / 2))
    fixed_second = sp.Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]])
    fixed_third = sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]) * fixed_second
    charge = sp.kronecker_product(spin_charge, sp.eye(3))
    hopping = sum(((sp.kronecker_product(sp.eye(4) - gamma[index + 1], item)
                    + sp.kronecker_product(sp.eye(4) + gamma[index + 1], item.T)) / 2
                   for index, item in enumerate((rotation, fixed_second, fixed_third))), sp.zeros(12))
    wilson = 4 * sp.eye(12) - hopping
    skew = charge * wilson
    entries = [[polynomial(skew[i, j]) for j in range(12)] for i in range(12)]
    mass_entries = [[polynomial(charge[i, j]) for j in range(12)] for i in range(12)]
    counts = {"pfaffian_multiplications": 0, "mass_jet_product_terms": 0}

    @lru_cache(None)
    def pfaffian(indices):
        if not indices:
            return RING.one
        value = RING.zero
        first = indices[0]
        for position in range(1, len(indices)):
            entry = entries[first][indices[position]]
            if entry:
                counts["pfaffian_multiplications"] += 1
                rest = indices[1:position] + indices[position + 1:]
                value += (-1) ** (position + 1) * entry * pfaffian(rest)
        return sphere(value)

    @lru_cache(None)
    def mass_pfaffian(indices):
        if not indices:
            return RING.zero
        value = RING.zero
        first = indices[0]
        for position in range(1, len(indices)):
            entry = entries[first][indices[position]]
            mass_entry = mass_entries[first][indices[position]]
            rest = indices[1:position] + indices[position + 1:]
            if mass_entry:
                counts["mass_jet_product_terms"] += 1
                value += (-1) ** (position + 1) * mass_entry * pfaffian(rest)
            if entry:
                counts["mass_jet_product_terms"] += 1
                value += (-1) ** (position + 1) * entry * mass_pfaffian(rest)
        return sphere(value)

    # Pf(C_spin)=-1 and Pf(C_spin tensor I_3)=-1 in this explicit ordering.
    # The coefficient of the ordered even list is
    # (-1)^sum(list) Pf(A_complement)/Pf(C).  No inverse is used.
    def source_coefficient(indices):
        complement = tuple(index for index in range(12) if index not in indices)
        return (-1) ** (sum(indices) + 1) * pfaffian(complement)

    def source_mass_coefficient(indices):
        complement = tuple(index for index in range(12) if index not in indices)
        return (-1) ** (sum(indices) + 1) * mass_pfaffian(complement)

    return {"pauli": pauli, "gamma": gamma, "spin_charge": spin_charge,
            "charge": charge, "unitary": unitary, "rotation": rotation,
            "fixed_second": fixed_second, "fixed_third": fixed_third,
            "wilson": wilson, "skew": skew, "entries": entries,
            "pfaffian": pfaffian, "mass_pfaffian": mass_pfaffian,
            "source_coefficient": source_coefficient,
            "source_mass_coefficient": source_mass_coefficient, "counts": counts}


def complete_source_polynomial(with_mass_jet=False):
    data = fixture_data()
    function = data["source_mass_coefficient" if with_mass_jet else "source_coefficient"]
    return {indices: function(indices) for number in range(0, 13, 2)
            for indices in combinations(range(12), number)}


def open_two_source_tensor():
    """All 66 open coefficients, preserving the full 12-coordinate measure."""
    data = fixture_data()
    return {indices: data["source_coefficient"](indices)
            for indices in combinations(range(12), 2)}


def pair_table_from_shared_moments(polynomials):
    """One shared signed tensor, followed by exact rational matrix products."""
    labels = tuple(polynomials)
    basis = sorted({powers for value in polynomials.values() for powers in value})
    coefficients = sp.Matrix([[QQ_I.to_sympy(polynomials[label].get(powers, QQ_I.zero))
                               for powers in basis] for label in labels])
    moments = sp.Matrix([[haar_monomial(tuple(a + b for a, b in zip(first, second)))
                          for second in basis] for first in basis])
    return labels, basis, coefficients, moments, coefficients * moments * coefficients.H


def auxiliary_source_rows():
    """Complete clover-form boundary rows, not a globally embedded lattice.

    At each of four auxiliary boundary labels, each of six clovers has four
    equal assigned holonomies L U R.  This makes F^a=-2 vector(L U R)^a.
    All six planes and all four spinor outputs are kept.  These are explicit
    polynomial row data for testing the local tensor; their temporal labels
    are not the original N/3-separated sites.
    """
    data = fixture_data()
    pauli, gamma, unitary = data["pauli"], data["gamma"], data["unitary"]
    units = [sp.eye(2)] + [sp.I * item for item in pauli]
    planes = list(combinations(range(4), 2))
    records = {}
    for point in range(4):
        electric, magnetic = [sp.zeros(4, 12), sp.zeros(4, 12)]
        for number, (mu, nu) in enumerate(planes):
            left = units[(number + point) % 4]
            right = units[(2 * number + point // 2) % 4]
            sign = (-1) ** ((point + 1) * number + point // 2)
            leaf = sign * left * unitary * right
            field = [sp.expand(sp.I * sp.trace(pauli[color] * (leaf - leaf.H)) / 2)
                     for color in range(3)]
            # Four identical leaves give F=(leaf-leaf^{-1})/2 and F^a=-2v_a.
            destination = electric if mu == 0 else magnetic
            spin_matrix = gamma[mu] * gamma[nu]
            for a in range(4):
                for spin in range(4):
                    for color in range(3):
                        destination[a, 3 * spin + color] += spin_matrix[a, spin] * field[color]
        records[point] = {"electric": electric, "magnetic": magnetic,
                          "chi": electric + magnetic,
                          "S0": gamma[0] * (magnetic - electric),
                          "T0": gamma[0] * electric}
    probe = records[0]["chi"]
    sinks = {"fixture_c": records[1]["chi"],
             "fixture_s": (records[2]["S0"] - records[3]["S0"]) / 2,
             "fixture_tau": (records[2]["T0"] - records[3]["T0"]) / 2}
    return probe, sinks


def contract_two_source_rows(sink, probe, source_coefficients=None):
    if source_coefficients is None:
        source_coefficients = open_two_source_tensor()
    sink_poly = [[polynomial(sink[a, i]) for i in range(12)] for a in range(4)]
    probe_poly = [[polynomial(probe[a, i]) for i in range(12)] for a in range(4)]
    return [[sphere(sum((
        (sink_poly[a][i] * probe_poly[b][j] - sink_poly[a][j] * probe_poly[b][i])
        * coefficient for (i, j), coefficient in source_coefficients.items()), RING.zero))
        for b in range(4)] for a in range(4)]


def scalar_readouts(correlations):
    data = fixture_data()
    answer = {}
    for family, matrix in correlations.items():
        for number, spin_matrix in enumerate((data["spin_charge"],
                                              data["spin_charge"] * data["gamma"][0]), 1):
            answer[family + str(number)] = sphere(sum((
                polynomial(spin_matrix[i, j]) * matrix[j][i]
                for i in range(4) for j in range(4)), RING.zero))
    return answer


@lru_cache(None)
def auxiliary_correlations():
    probe, sinks = auxiliary_source_rows()
    return {name: contract_two_source_rows(sink, probe) for name, sink in sinks.items()}


@lru_cache(None)
def fixture_polynomials():
    """Six auxiliary readout polynomials, exact sparse exponent dictionaries."""
    return scalar_readouts(auxiliary_correlations())


THIRTEEN_PAIRS = (
    ("fixture_c1", "fixture_c1"), ("fixture_c2", "fixture_c2"),
    ("fixture_s1", "fixture_s1"), ("fixture_s2", "fixture_s2"),
    ("fixture_tau1", "fixture_tau1"), ("fixture_tau2", "fixture_tau2"),
    ("fixture_s2", "fixture_s1"), ("fixture_c1", "fixture_c2"),
    ("fixture_tau1", "fixture_tau2"), ("fixture_s2", "fixture_c1"),
    ("fixture_s2", "fixture_c2"), ("fixture_s1", "fixture_c1"),
    ("fixture_s1", "fixture_c2"))


def encode_polynomial(polynomial_value):
    return [{"powers": list(powers), "coefficient": str(QQ_I.to_sympy(value))}
            for powers, value in sorted(polynomial_value.items())]
