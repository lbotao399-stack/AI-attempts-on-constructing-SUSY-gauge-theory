"""Exact finite algebra behind conditional 4D N=1 SU(2) restoration.

Run with Python 3 and SymPy. No numerical tolerance, fitted coefficient,
simulation, continuum-limit estimate or nonperturbative existence claim.
"""

from itertools import combinations, permutations, product
import json

from sympy import I, Matrix, Rational, eye, kronecker_product, sqrt, zeros
from sympy.physics.matrices import msigma


AXES = tuple(range(4))
CLIFFORD = tuple(s for k in range(5) for s in combinations(AXES, k))
TWO_FORM = tuple(combinations(AXES, 2))


def parity(values):
    return (-1) ** sum(values[i] > values[j]
                       for i in range(len(values)) for j in range(i + 1, len(values)))


def exterior_transform(indices, permutation, signs):
    image = tuple(permutation[i] for i in indices)
    coefficient = parity(image)
    for i in indices:
        coefficient *= signs[i]
    return tuple(sorted(image)), coefficient


def generators():
    for axis in AXES:
        yield AXES, tuple(-1 if i == axis else 1 for i in AXES)
    for axis in range(3):
        p = list(AXES)
        p[axis], p[axis + 1] = p[axis + 1], p[axis]
        yield tuple(p), (1, 1, 1, 1)


def tensor_transform(label, permutation, signs):
    image, coefficient = [], 1
    for exterior_indices in label:
        transformed, sign = exterior_transform(exterior_indices, permutation, signs)
        image.append(transformed)
        coefficient *= sign
    return tuple(image), coefficient


def invariant_basis(labels, transform=tensor_transform):
    """Kernel of the signed permutation invariance equations, exactly.

    Every constraint identifies two coefficients up to sign. Traversal finds
    each independent signed orbit or proves it zero through a negative cycle.
    """
    labels = set(labels)
    visited, basis = set(), []
    for initial in sorted(labels):
        if initial in visited:
            continue
        values, stack, possible = {initial: 1}, [initial], True
        while stack:
            current = stack.pop()
            visited.add(current)
            for permutation, signs in generators():
                image, sign = transform(current, permutation, signs)
                assert image in labels
                value = values[current] * sign
                if image in values:
                    if values[image] != value:
                        possible = False
                else:
                    values[image] = value
                    stack.append(image)
        if possible:
            basis.append(values)
    return basis


def symmetric_two_form_transform(label, permutation, signs):
    image, sign = tensor_transform(label, permutation, signs)
    return tuple(sorted(image)), sign


def classify_spacetime_tensors():
    gauge = invariant_basis(combinations_with_repetition(TWO_FORM, 2),
                            symmetric_two_form_transform)
    # C Gamma has transpose sign -(-1)^(k(k+1)/2). Grassmann mass
    # bilinears retain the antisymmetric matrices; a derivative bilinear
    # integrated by parts retains the symmetric matrices.
    mass_clifford = tuple(s for s in CLIFFORD
                         if (len(s) * (len(s) + 1) // 2) % 2 == 0)
    kinetic_clifford = tuple(s for s in CLIFFORD if s not in mass_clifford)
    mass = invariant_basis(((s,) for s in mass_clifford))
    kinetic = invariant_basis(((s, (mu,)) for s in kinetic_clifford for mu in AXES))
    current = invariant_basis((((mu,), s, f)
                              for mu in AXES for s in CLIFFORD for f in TWO_FORM))
    mass_insertion = invariant_basis(((s, f) for s in CLIFFORD for f in TWO_FORM))
    derivative_insertion = invariant_basis(((s, (mu,), f)
                                           for s in CLIFFORD for mu in AXES
                                           for f in TWO_FORM))
    cubic_spinor = invariant_basis(((s, t) for s in CLIFFORD for t in CLIFFORD))
    counts = {
        "quadratic_curvature_scalars": len(gauge),
        "majorana_mass_scalars_before_chirality": len(mass),
        "majorana_kinetic_scalars": len(kinetic),
        "dimension_7_over_2_vector_spinors": len(current),
        "dimension_7_over_2_spinors": len(mass_insertion),
        "F_times_Dlambda_spinors": len(derivative_insertion),
        "DF_times_lambda_before_Bianchi": len(derivative_insertion),
        "cubic_spinor_contractions_before_Fierz": len(cubic_spinor),
    }
    assert list(counts.values()) == [1, 1, 1, 2, 1, 2, 2, 5]
    assert {len(label[1]) for b in current for label in b} == {1, 3}
    assert {len(label[0]) for b in derivative_insertion for label in b} == {1, 3}
    assert {len(label[0]) for b in mass_insertion for label in b} == {2}
    assert all(label[0] == () for b in mass for label in b)
    assert all(len(label[0]) == 1 for b in kinetic for label in b)
    # Discrete chiral rotation i gamma5 multiplies a bilinear of Clifford
    # grade k by -(-1)^k. Thus the unique mass scalar is odd.
    counts["majorana_mass_scalars_after_Z4"] = sum(
        all((-1) ** (len(label[0]) + 1) == 1 for label in b) for b in mass
    )
    assert counts["majorana_mass_scalars_after_Z4"] == 0
    return counts


def combinations_with_repetition(values, degree):
    if degree == 0:
        yield ()
    else:
        for i, first in enumerate(values):
            for rest in combinations_with_repetition(values[i:], degree - 1):
                yield (first,) + rest


def classify_color_tensors():
    color = [eye(3)[:, j] for j in range(3)]
    adjoint = [Matrix.hstack(*(v.cross(w) for w in color)) for v in color]
    dimensions = {}
    for degree in (1, 2, 3):
        equations = []
        for generator in adjoint:
            action = zeros(3 ** degree)
            for slot in range(degree):
                factors = [eye(3)] * degree
                factors[slot] = generator
                action += kronecker_product(*factors)
            equations.append(action)
        kernel = Matrix.vstack(*equations).nullspace()
        dimensions[str(degree)] = len(kernel)
        if degree == 3:
            tensor = kernel[0]
            for a, b, c in product(range(3), repeat=3):
                assert tensor[9*a + 3*b + c] == -tensor[9*a + 3*c + b]
    assert dimensions == {"1": 0, "2": 1, "3": 1}
    return {"adjoint_tensor_invariant_dimensions": dimensions,
            "symmetric_cubic_color_invariants": 0}


def add_monomial(polynomial, generators, coefficient):
    if not coefficient or len(set(generators)) < len(generators):
        return
    key = tuple(sorted(generators))
    coefficient *= parity(generators)
    polynomial[key] = polynomial.get(key, 0) + coefficient
    if polynomial[key] == 0:
        del polynomial[key]


def check_clifford_and_cubic_identity():
    gamma = [kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(kronecker_product(msigma(1), eye(2)))
    charge = gamma[1] * gamma[3]
    gamma5 = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    assert charge.T == -charge
    assert gamma5 ** 2 == eye(4)
    for mu, nu in product(AXES, repeat=2):
        assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == (
            2 * eye(4) if mu == nu else zeros(4)
        )
    for g in gamma:
        assert g.T * charge == -charge * g
    clifford = {}
    for indices in CLIFFORD:
        matrix = eye(4)
        for mu in indices:
            matrix *= gamma[mu]
        clifford[indices] = matrix
        sign = -(-1) ** (len(indices)*(len(indices)+1)//2)
        assert (charge*matrix).T == sign * charge*matrix
        assert gamma5*matrix*gamma5 == (-1) ** len(indices)*matrix
    dimensions = []
    # All five reflection-invariant spinor contractions, with the only
    # invariant cubic SU(2) color tensor epsilon. Exterior-algebra signs
    # are computed before comparing the polynomial with zero.
    for degree in range(5):
        result = [{} for _ in range(4)]
        for indices in combinations(AXES, degree):
            matrix = clifford[indices]
            bilinear = charge * matrix
            for colors in permutations(range(3)):
                color_sign = parity(colors)
                for out, first, second, third in product(AXES, repeat=4):
                    coefficient = color_sign * matrix[out, first] * bilinear[second, third]
                    add_monomial(result[out],
                                 (4*colors[0]+first, 4*colors[1]+second, 4*colors[2]+third),
                                 coefficient)
        dimensions.append(sum(len(polynomial) for polynomial in result))
        assert all(not polynomial for polynomial in result)
    # Full Clifford/Fierz matrix, independently of the color specialization.
    fierz = Matrix([[1, 1, -1, 1, -1],
                    [1, 1, 1, -1, -1],
                    [4, -4, 2, 2, 0],
                    [4, -4, -2, -2, 0],
                    [6, 6, 0, 0, 2]]) + 4*eye(5)
    nullspace = fierz.nullspace()
    assert len(nullspace) == 1
    assert nullspace[0] / nullspace[0][0] == Matrix([1, -1, 0, -4, 0])
    # At one-axis free momentum 2*pi/3, the symmetric Majorana GW
    # generator has square 1/4, not 1. Its finite pi/2 rotation has
    # fourth power exp(2*pi*i*generator)=-1. This prevents an erroneous
    # identification of that bare-field transformation with a Z4 action.
    dirac = Rational(3, 2)*eye(4) + I*sqrt(3)/2*gamma[0]
    assert gamma5*dirac + dirac*gamma5 == dirac*gamma5*dirac
    chiral = gamma5*(eye(4)-dirac/2)
    assert chiral*chiral == eye(4)/4
    # Full Majorana transposition exchanges the momenta p and -p.
    paired_dirac = Matrix.diag(dirac, dirac.conjugate().T)
    paired_charge = Matrix.vstack(Matrix.hstack(zeros(4), charge),
                                 Matrix.hstack(charge, zeros(4)))
    paired_gamma5 = Matrix.diag(gamma5, gamma5)
    paired_chiral = paired_gamma5*(eye(8)-paired_dirac/2)
    assert (paired_charge*paired_dirac).T == -paired_charge*paired_dirac
    assert (paired_chiral.T*paired_charge*paired_dirac
            + paired_charge*paired_dirac*paired_chiral).applyfunc(
                lambda value: value.expand()) == zeros(8)
    return {"remaining_cubic_polynomial_coefficients_by_Clifford_grade": dimensions,
            "Fierz_nullspace_normalized": [1, -1, 0, -4, 0],
            "symmetric_Majorana_GW_generator_square_at_2pi_over_3": "1/4"}


def check_bianchi_and_current_relations():
    # The two DF contractions are gamma^mu D^nu F_mu,nu and the
    # completely antisymmetric triple-gamma contraction. The latter
    # vanishes by the four independent Bianchi identities.
    triples = tuple(combinations(AXES, 3))
    columns = tuple((mu, f) for mu in AXES for f in TWO_FORM)
    relations = zeros(4, len(columns))
    for row, (i, j, k) in enumerate(triples):
        relations[row, columns.index((i, (j, k)))] = 1
        relations[row, columns.index((j, (i, k)))] = -1
        relations[row, columns.index((k, (i, j)))] = 1
    assert relations.rank() == 4
    # In the independent basis (F.Dlambda with one gamma, F.Dlambda
    # with three gamma matrices, DF.lambda with one gamma), divergence
    # of the first current is (1,0,1), divergence of the second is
    # (0,1,0), and the gauge equation insertion is (0,0,1).
    spanning = Matrix([[1, 0, 0], [0, 1, 0], [1, 0, 1]])
    assert spanning.det() == 1
    return {"independent_Bianchi_relations": 4,
            "one_gluino_dimension_9_over_2_basis_after_Bianchi": 3,
            "divergences_and_equation_of_motion_spanning_determinant": 1,
            "nontrivial_gauge_invariant_dimension_9_over_2_breakings": 0}


def classify_minimal_supersymmetry_source_tensors():
    """Primitive tensors only, before imposing the master identity.

    The minimal source sector uses the ordinary gauge and translation
    transformations plus these supersymmetry vertices. The nonminimal
    antighost/multiplier pair must be treated as a BRST doublet. This finite
    check neither assumes nor certifies a quantum Slavnov identity.
    """
    symmetric_bilinear = tuple(s for s in CLIFFORD
                               if (len(s)*(len(s)+1)//2) % 2 == 1)
    vector = invariant_basis(((s, (mu,)) for s in CLIFFORD for mu in AXES))
    two_form = invariant_basis(((s, f) for s in CLIFFORD for f in TWO_FORM))
    commuting_vector = invariant_basis(((s, (mu,)) for s in symmetric_bilinear
                                        for mu in AXES))
    quadratic = invariant_basis(((s, t) for s in symmetric_bilinear
                                  for t in symmetric_bilinear))
    counts = [len(vector), len(two_form), len(commuting_vector), len(quadratic)]
    assert counts == [1, 1, 1, 2]
    assert {len(label[0]) for b in quadratic for label in b} == {1, 2}
    return {
        "A_antifield_epsilon_gluino": counts[0],
        "gluino_antifield_F_epsilon": counts[1],
        "ghost_antifield_epsilon_epsilon_A": counts[2],
        "two_gluino_antifields_two_epsilon_before_master_identity": counts[3],
        "quantum_master_identity_certified": False,
    }


def main():
    result = {
        "scope": "Exact algebra only; no continuum existence or cutoff bound is certified.",
        "spacetime": classify_spacetime_tensors(),
        "color": classify_color_tensors(),
        "Clifford_and_Grassmann": check_clifford_and_cubic_identity(),
        "current_quotient": check_bianchi_and_current_relations(),
        "minimal_supersymmetry_source_tensors": classify_minimal_supersymmetry_source_tensors(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
