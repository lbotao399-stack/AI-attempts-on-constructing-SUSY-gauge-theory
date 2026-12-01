"""Zero-mode-safe coefficient tests of the separated chiral-selection lemma.

The finite algebraic models test Ginsparg-Wilson/Berezin identities only.
They are not substitutes for SU(2) gauge backgrounds or a continuum theory.
"""

from itertools import product
import json

from sympy import Matrix, Rational, eye, kronecker_product, zeros


def wedge_sign(left, right):
    return (-1) ** sum(bin(right & ((1 << i) - 1)).count("1")
                       for i in range(left.bit_length()) if left & (1 << i))


def coefficient(polynomial, mask, value):
    if value:
        polynomial[mask] = polynomial.get(mask, 0) + value
        if polynomial[mask] == 0:
            del polynomial[mask]


def gaussian_exterior_density(antisymmetric):
    assert antisymmetric.T == -antisymmetric
    density = {0: 1}
    for i in range(antisymmetric.rows):
        for j in range(i + 1, antisymmetric.cols):
            value = -antisymmetric[i, j]
            if not value:
                continue
            pair = (1 << i) | (1 << j)
            previous = list(density.items())
            for mask, old in previous:
                if not mask & pair:
                    coefficient(density, mask | pair, old * value * wedge_sign(mask, pair))
    return density


def integral(density, mask, dimension):
    complement = ((1 << dimension) - 1) ^ mask
    return density.get(complement, 0) * wedge_sign(complement, mask)


def derivation(matrix, mask):
    indices = [i for i in range(matrix.rows) if mask & (1 << i)]
    result = {}
    for position, old in enumerate(indices):
        for new in range(matrix.cols):
            value = matrix[old, new]
            if not value:
                continue
            replaced = indices.copy()
            replaced[position] = new
            if len(set(replaced)) != len(replaced):
                continue
            inversions = sum(replaced[i] > replaced[j]
                             for i in range(len(replaced))
                             for j in range(i + 1, len(replaced)))
            coefficient(result, sum(1 << i for i in replaced), (-1)**inversions*value)
    return result


def evaluate(density, polynomial, dimension):
    return sum(value*integral(density, mask, dimension)
               for mask, value in polynomial.items())


def index_model(number_of_site_modes):
    # Four sites and four spinor coordinates per site. C is strictly
    # site-local. A rational orthonormal Hadamard frame spreads the zero
    # modes across sites; no inverse kinetic matrix is ever used.
    hadamard = Matrix([[1, 1, 1, 1], [1, -1, 1, -1],
                       [1, 1, -1, -1], [1, -1, -1, 1]])/2
    frame = hadamard[:, :number_of_site_modes]
    site_matrix = frame*frame.T
    charge_spin = Matrix([[0, -1, 0, 0], [1, 0, 0, 0],
                          [0, 0, 0, 1], [0, 0, -1, 0]])
    chirality_spin = Matrix.diag(1, 1, -1, -1)
    positive_spin = Matrix.diag(1, 1, 0, 0)
    charge = kronecker_product(eye(4), charge_spin)
    chirality = kronecker_product(eye(4), chirality_spin)
    zero_modes = kronecker_product(site_matrix, positive_spin)
    dirac = 2*(eye(16)-zero_modes)
    assert chirality*dirac+dirac*chirality == dirac*chirality*dirac
    assert dirac.T == chirality*dirac*chirality
    assert (charge*dirac).T == -charge*dirac
    axial = chirality*(eye(16)-dirac/2)
    index = int(axial.trace())
    assert index == 2*number_of_site_modes
    assert axial.T*charge*dirac + charge*dirac*axial == zeros(16)
    assert 16-dirac.rank() == index
    density = gaussian_exterior_density(charge*dirac)
    assert integral(density, 0, 16) == 0

    checked, nonzero, wrong_Z4 = 0, 0, 0
    for choices in product(range(-1, 4), repeat=4):
        selected = [4*site+spin for site, spin in enumerate(choices) if spin >= 0]
        mask = sum(1 << i for i in selected)
        value = integral(density, mask, 16)
        ordinary_charge = sum(1 if i % 4 < 2 else -1 for i in selected)
        # Every polynomial here contains at most one variable at each site.
        exact_axial = evaluate(density, derivation(axial, mask), 16)
        ordinary_axial = evaluate(density, derivation(chirality, mask), 16)
        assert exact_axial == index*value
        assert ordinary_axial == exact_axial
        assert (ordinary_charge-index)*value == 0
        checked += 1
        if value:
            nonzero += 1
            if ordinary_charge % 4 != 0:
                wrong_Z4 += 1
    assert checked == 625 and nonzero > 0
    if index == 4:
        assert wrong_Z4 == 0
    if index == 2:
        assert wrong_Z4 > 0

    result = {"index": index, "dimension_of_zero_mode_space": index,
              "vacuum_Berezin_integral": "0", "separated_monomials_checked": checked,
              "nonzero_separated_monomials": nonzero,
              "nonzero_separated_monomials_odd_under_ordinary_Z4": wrong_Z4}
    if index == 4:
        separated = (0, 4, 9, 13)
        mask = sum(1 << i for i in separated)
        value = integral(density, mask, 16)
        assert value != 0
        result["example_nonzero_separated_four_gluino_integral"] = str(value)
        # Add both negative-chirality variables at site zero. The contact
        # correction is now essential: the ordinary chiral charge is 2,
        # while the exact axial generator still gives index 4.
        contact_mask = mask | (1 << 2) | (1 << 3)
        contact_value = integral(density, contact_mask, 16)
        assert contact_value != 0
        exact = evaluate(density, derivation(axial, contact_mask), 16)
        ordinary = evaluate(density, derivation(chirality, contact_mask), 16)
        assert exact == 4*contact_value
        assert ordinary == 2*contact_value
        result["coincident_example_integral"] = str(contact_value)
        result["coincident_example_exact_axial_charge"] = "4"
        result["coincident_example_ordinary_axial_charge"] = "2"
        result["coincident_example_missing_contact_term"] = str(exact-ordinary)
    return result


if __name__ == "__main__":
    print(json.dumps({
        "scope": "Exact finite Berezin coefficients; neither index divisibility for reconstructed SU(2) bundles nor continuum convergence is certified.",
        "index_four_zero_mode_test": index_model(2),
        "even_index_is_not_sufficient_test": index_model(1),
    }, indent=2, sort_keys=True))
