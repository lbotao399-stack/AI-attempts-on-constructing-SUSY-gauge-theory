"""Separately implemented full-clover and filtered thermal algebra.

This program assigns no physical transfer spectrum or interacting expectation.
All Laurent coefficients, color contractions and four spinor outputs are kept.
"""
from collections import defaultdict
from fractions import Fraction
import json
import sympy as s

from pathlib import Path
import hashlib

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
REPOSITORY = PACKET.parents[4]
INPUT = "dd7e11c123c06a6d04a54d472648f33054741565"
TREE = "5c256ff2f6a82e277b54bfe3851b45d70871029d"


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def exact_checks():
    z = s.symbols("z1 z2 z3", nonzero=True)
    inverse = {value: 1/value for value in z}


    def phase(position):
        return s.prod(z[i]**position[i] for i in range(3))


    def four_leaves(i, j):
        return ((i+1, j+1, -i-1, -j-1),
                (j+1, -i-1, -j-1, i+1),
                (-i-1, -j-1, i+1, j+1),
                (-j-1, i+1, j+1, -i-1))


    def tangent_leaf(steps):
        position = [0, 0, 0]
        coefficient = [s.Integer(0)]*3
        for step in steps:
            direction = abs(step)-1
            if step > 0:
                coefficient[direction] += phase(position)
                position[direction] += 1
            else:
                position[direction] -= 1
                coefficient[direction] -= phase(position)
        assert position == [0, 0, 0]
        return coefficient


    clover = {}
    for i in range(3):
        for j in range(3):
            if i == j:
                clover[i, j] = [s.Integer(0)]*3
                continue
            leaves = [tangent_leaf(leaf) for leaf in four_leaves(i, j)]
            clover[i, j] = [s.expand(sum(leaf[k] for leaf in leaves)/4)
                            for k in range(3)]
            expected = [s.Integer(0)]*3
            expected[i] = (1+1/z[i])*(1/z[j]-z[j])/4
            expected[j] = (1+1/z[j])*(z[i]-1/z[i])/4
            assert all(s.expand(a-b) == 0
                       for a, b in zip(clover[i, j], expected))
    for i in range(3):
        for j in range(3):
            assert all(s.expand(a+b) == 0
                       for a, b in zip(clover[i, j], clover[j, i]))

    magnetic = s.zeros(3)
    for i in range(3):
        for j in range(3):
            magnetic[i, j] = s.expand(sum(
                s.LeviCivita(i, k, l)*clover[k, l][j]/2
                for k in range(3) for l in range(3)))
            expected = sum(s.LeviCivita(i, k, j)*(z[k]-1/z[k])*(1+1/z[j])/4
                           for k in range(3))
            assert s.expand(magnetic[i, j]-expected) == 0

    endpoint_derivative = s.Matrix(3, 3, lambda i, j:
                                   s.expand(magnetic[i, j]*(1+z[j])))
    defect = (endpoint_derivative-endpoint_derivative.T.subs(inverse,
              simultaneous=True)).applyfunc(s.expand)
    for i in range(3):
        for j in range(3):
            expected = sum(s.LeviCivita(i, k, j)*(z[k]-1/z[k])*
                           (z[j]+1/z[j]-z[i]-1/z[i])/4
                           for k in range(3))
            assert s.expand(defect[i, j]-expected) == 0

    # Full spatial/color contraction. The color tensor is the complete identity.
    square = s.expand(3*sum(defect[i, j]*defect[i, j].subs(
        inverse, simultaneous=True) for i in range(3) for j in range(3)))
    constant, exponents = s.Integer(0), set()
    for term in s.Add.make_args(square):
        powers = term.as_powers_dict()
        vector = tuple(int(powers.get(value, 0)) for value in z)
        exponents.add(vector)
        if vector == (0, 0, 0):
            constant += term
    assert constant == 9
    assert max(abs(power) for vector in exponents for power in vector) == 2
    for period in (36, 39):
        # Exact finite Fourier orthogonality, with every momentum retained.
        total = s.Integer(0)
        for term in s.Add.make_args(square):
            powers = term.as_powers_dict()
            vector = tuple(int(powers.get(value, 0)) for value in z)
            if all(power % period == 0 for power in vector):
                total += term*period**3
        assert total == 9*period**3
    root_of_unity = (-1+s.I*s.sqrt(3))/2
    value = square.subs({z[0]: root_of_unity, z[1]: 1, z[2]: root_of_unity})
    assert s.simplify(s.expand_complex(value)) == s.Rational(81, 4)

    # Complete Clifford contraction in four output positions.
    pauli = [s.Matrix([[0, 1], [1, 0]]),
             s.Matrix([[0, -s.I], [s.I, 0]]),
             s.diag(1, -1)]
    gamma = [s.diag(1, 1, -1, -1)]
    zero = s.zeros(2)
    for matrix in pauli:
        gamma.append(s.BlockMatrix([[zero, s.I*matrix],
                                   [-s.I*matrix, zero]]).as_explicit())
    chirality = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    for i in range(4):
        for j in range(4):
            assert gamma[i]*gamma[j]+gamma[j]*gamma[i] == (
                2*s.eye(4) if i == j else s.zeros(4))
    for i in range(3):
        expected = -sum((s.LeviCivita(i, j, k)*gamma[j+1]*gamma[k+1]/2
                         for j in range(3) for k in range(3)), s.zeros(4))
        assert chirality*gamma[0]*gamma[i+1] == expected
        for j in range(3):
            assert s.trace((gamma[0]*gamma[i+1]).H*
                           gamma[0]*gamma[j+1]) == (4 if i == j else 0)

    # Sewn products are derived directly from left/right multiplication.
    r, v = s.symbols("r v", positive=True)


    def paired(period, separation):
        return r**(period-separation)*v**separation + v**(period-separation)*r**separation


    def centered_negative(period, separation):
        return (paired(period, separation-1)-paired(period, separation+1))/2


    stencil = {}
    for shift, coefficient in enumerate((1, -2, 1)):
        stencil[shift-1] = stencil.get(shift-1, 0)+Fraction(coefficient, 2)
        stencil[shift+1] = stencil.get(shift+1, 0)-Fraction(coefficient, 2)
    assert {k: v for k, v in stencil.items() if v} == {
        -1: Fraction(1, 2), 0: -1, 2: 1, 3: Fraction(-1, 2)}
    norm = defaultdict(int)
    for left, a in enumerate((1, -2, 1)):
        for right, b in enumerate((1, -2, 1)):
            norm[left+right] += a*b
    assert [norm[i] for i in range(5)] == [1, -4, 6, -4, 1]
    norm_stencil = defaultdict(Fraction)
    for shift, coefficient in norm.items():
        norm_stencil[shift-1] += Fraction(coefficient, 2)
        norm_stencil[shift+1] -= Fraction(coefficient, 2)
    assert [norm_stencil[i] for i in range(-1, 6)] == [
        Fraction(1, 2), -2, Fraction(5, 2), 0,
        Fraction(-5, 2), 2, Fraction(-1, 2)]
    thermal = []
    for period in (36, 39):
        t = period//3
        weight = (r*v)**(t-1)*(r**2-v**2)*(r**t-v**t)/2
        assert s.expand(centered_negative(period, t)-weight) == 0
        filtered = sum(a*paired(period+2, t+j)
                       for j, a in enumerate((1, -2, 1)))
        assert s.expand(filtered-(r-v)**2*paired(period, t)) == 0
        derivative = sum(a*paired(period+2, t+j)
                         for j, a in stencil.items())
        assert s.expand(derivative-(r-v)**2*weight) == 0
        full_norm = sum(a*paired(period+4, t+j) for j, a in norm.items())
        assert s.expand(full_norm-(r-v)**4*paired(period, t)) == 0
        norm_derivative = sum(a*paired(period+4, t+j)
                              for j, a in norm_stencil.items())
        assert s.expand(norm_derivative-(r-v)**4*weight) == 0
        original_length = period+2
        flipped = {1, original_length-1}
        affected = [time for time in range(original_length)
                    if (time in flipped) != ((time+1) % original_length in flipped)]
        assert affected == [0, 1, original_length-2, original_length-1]
        thermal.append({"N": period, "all_two_arc_powers_checked": True,
                        "full_temporal_plaquettes_in_center_pair": 12*period**3})
    assert sum((1, -2, 1)) == 0
    assert sum(stencil.values()) == 0 and sum(norm_stencil.values()) == 0

    # All four complex output rows in the signed variational identity.
    electric_real = s.symbols("er0:4", real=True)
    electric_imaginary = s.symbols("ei0:4", real=True)
    magnetic_real = s.symbols("br0:4", real=True)
    magnetic_imaginary = s.symbols("bi0:4", real=True)
    multiplier = s.symbols("multiplier", real=True)
    electric = s.Matrix([a+s.I*b for a, b in zip(electric_real, electric_imaginary)])
    magnetic = s.Matrix([a+s.I*b for a, b in zip(magnetic_real, magnetic_imaginary)])
    electric_square = (electric.H*electric)[0]
    magnetic_square = (magnetic.H*magnetic)[0]
    cross = s.re((electric.H*magnetic)[0]).expand(complex=True)
    for sign in (-1, 1):
        trial = (1+sign*multiplier)*electric
        shifted = electric+magnetic/2
        direct = 2*s.re((trial.H*shifted)[0])-(trial.H*trial)[0]-magnetic_square/4
        target = electric_square+cross-magnetic_square/4 + sign*multiplier*cross - multiplier**2*electric_square
        assert s.expand_complex(direct-target).expand() == 0

    record = {
        "passed": True, "additional_primary_groups": 0,
        "additional_diagnostic_groups": 0,
        "complete_oriented_clover_planes": 6, "leaves_per_plane": 4,
        "complete_color_count": 3, "complete_spinor_output_count": 4,
        "complete_tangent_norm_at_admitted_momentum": "81/4",
        "complete_all_momentum_tangent_norm": "9*N**3",
        "maximum_Laurent_frequency_per_coordinate": 2,
        "mixed_filtered_centered_stencil": {str(k): str(v) for k, v in stencil.items() if v},
        "norm_all_nine_products": [norm[i] for i in range(5)],
        "norm_centered_stencil": [str(norm_stencil[i]) for i in range(-1, 6)],
        "thermal_checks": thermal,
        "both_variational_signs_and_all_four_complex_outputs_checked": True,
        "physical_integral_evaluated": False,
        "physical_variational_margin_certified": False,
    }

    return record


def review_bindings():
    review = json.loads((HERE / "root_interference_review.json").read_text())
    assert review["input_commit"] == INPUT and review["input_tree"] == TREE
    assert review["coordinator_authorship_contributions"]
    assert review["author_independent_analytic_scope_review"] == "reviews/signed_acceptance_interference_scope.md"
    for row in review["bindings"]:
        raw = (PACKET / row["path"]).read_bytes()
        assert len(raw) == row["bytes"]
        assert hashlib.sha256(raw).hexdigest() == row["sha256"]
        assert git_blob(raw) == row["git_blob"]
    provenance = json.loads((PACKET / "interference/source_provenance.json").read_text())
    assert provenance["input_commit"] == INPUT and provenance["input_tree"] == TREE
    assert len(provenance["sources"]) == 8
    for row in provenance["sources"]:
        copy = row.get("copy", row.get("local"))
        raw = (PACKET / "interference" / copy).read_bytes()
        assert raw == (REPOSITORY / row["repository_path"]).read_bytes()
        assert len(raw) == row["bytes"] and git_blob(raw) == row["git_blob"]
        assert hashlib.sha256(raw).hexdigest() == row["sha256"]
    return len(review["bindings"])


def main():
    bindings = review_bindings()
    record = exact_checks()
    record.update({"input_commit": INPUT, "input_tree": TREE,
                   "review_bindings_checked": bindings,
                   "original_complete_sources_checked": 8})
    frozen = json.loads((HERE / "root_interference_review_replay.json").read_text())
    assert record == frozen
    print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
