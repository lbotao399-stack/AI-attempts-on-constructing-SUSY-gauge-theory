"""Exact native-original S4 derivative/curvature spinor classification.

Issue #23. Original gamma, C, Pauli and physical-gluino conventions are
unchanged. This is a finite tensor/continuum-jet calculation, not a quantum
equations-of-motion or renormalized-insertion theorem.
"""

from collections import Counter
from itertools import combinations, permutations

from sympy import I, Matrix, expand, eye, kronecker_product, symbols, zeros
from sympy.physics.matrices import msigma


AXES = tuple(range(4))
PAIRS = tuple(combinations(AXES, 2))
TRIPLES = tuple(combinations(AXES, 3))
INPUTS = tuple((a, b, c) for a in AXES for b, c in PAIRS)
OUTPUTS = tuple((a,) for a in AXES) + TRIPLES


def sign(order):
    return (-1) ** sum(order[i] > order[j]
                      for i in range(len(order))
                      for j in range(i + 1, len(order)))


def add(*terms):
    result = {}
    for coefficient, form in terms:
        for key, value in form.items():
            result[key] = result.get(key, 0) + coefficient * value
    return {key: value for key, value in result.items() if value}


def wedge(first, second):
    result = {}
    for a, x in first.items():
        for b, y in second.items():
            if len(set(a + b)) < len(a + b):
                continue
            key = tuple(sorted(a + b))
            result[key] = result.get(key, 0) + sign(a + b) * x * y
    return {key: value for key, value in result.items() if value}


def contract_n(form):
    result = {}
    for axes, value in form.items():
        for j in range(len(axes)):
            key = axes[:j] + axes[j+1:]
            result[key] = result.get(key, 0) + (-1)**j * value
    return {key: value for key, value in result.items() if value}


def transform(form, permutation):
    result = {}
    for axes, value in form.items():
        mapped = tuple(permutation[a] for a in axes)
        result[tuple(sorted(mapped))] = sign(mapped) * value
    return result


def forms(a, b, c):
    """Eight columns in the order printed in derivative_basis.md."""
    ea, eb, ec = ({(j,): 1} for j in (a, b, c))
    n = {(j,): 1 for j in AXES}
    pair = wedge(eb, ec)
    contraction = add((1, ec), (-1, eb))
    return (
        add((int(a == b), ec), (-int(a == c), eb)),
        add((int(a == b), eb), (-int(a == c), ec)),
        contraction,
        add((int(a == b) - int(a == c), n)),
        wedge(ea, pair),
        wedge(n, pair),
        wedge(wedge(n, ea), contraction),
        add((int(a == b) + int(a == c), wedge(n, pair))),
    )


def coefficient_matrices():
    return tuple(Matrix([[forms(*labels)[j].get(output, 0)
                          for labels in INPUTS]
                         for output in OUTPUTS]) for j in range(8))


def character_checks():
    classes = Counter()
    full_sum = 0
    proper_sum = 0
    bianchi_sum = 0
    gauge_sum = 0
    even_sum = 0
    for order in permutations(AXES):
        rotation = eye(4)[:, list(order)]
        vector = rotation.trace()
        two_form = (vector**2 - (rotation**2).trace()) / 2
        three_form = rotation.det() * vector
        odd = vector + three_form
        domain = vector * two_form
        even = 1 + two_form + rotation.det()
        cycle_lengths = []
        visited = set()
        for start in AXES:
            if start not in visited:
                cycle = 0
                current = start
                while current not in visited:
                    visited.add(current)
                    cycle += 1
                    current = order[current]
                cycle_lengths.append(cycle)
        classes[(tuple(sorted(cycle_lengths)), vector, two_form,
                 three_form, domain, odd)] += 1
        full_sum += domain * odd
        if rotation.det() == 1:
            proper_sum += domain * odd
        bianchi_sum += three_form * odd
        gauge_sum += vector * odd
        even_sum += two_form * even
    assert full_sum == 24 * 8
    assert proper_sum == 12 * 16
    assert bianchi_sum == 24 * 2
    assert gauge_sum == 24 * 2
    assert even_sum == 24 * 2
    assert all(domain == (24 if cycles == (1, 1, 1, 1) else 0)
               for cycles, _, _, _, domain, _ in classes)
    print('S4 character rows (cycle lengths, V, wedge2, wedge3, domain, odd; size):')
    for row, size in sorted(classes.items()):
        print(row, size)
    print('Full S4 derivative multiplicity: 8; A4-only negative control: 16.')


def covariance_and_independence():
    for order in permutations(AXES):
        for a, b, c in INPUTS:
            mapped_pair = (order[b], order[c])
            right = forms(order[a], *sorted(mapped_pair))
            for j, left in enumerate(forms(a, b, c)):
                assert transform(left, order) == add((sign(mapped_pair), right[j]))
    matrices = coefficient_matrices()
    for name, selected, out in (('vector', matrices[:4], OUTPUTS[:4]),
                                 ('three-form', matrices[4:], OUTPUTS[4:])):
        offset = 0 if name == 'vector' else 4
        columns = Matrix.hstack(*(m[offset:offset+4, :].reshape(96, 1)
                                  for m in selected))
        pivots = columns.T.rref()[1]
        assert len(pivots) == 4
        minor = columns[list(pivots), :]
        assert minor.det() != 0
        labels = [(out[p // 24], INPUTS[p % 24]) for p in pivots]
        print(name, 'independence rows:', labels)
        print(name, 'minor:', minor.tolist(), 'determinant:', minor.det())
    return matrices


def clifford_and_bianchi(matrices):
    gamma = [kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(kronecker_product(msigma(1), eye(2)))
    gamma_n = sum(gamma, zeros(4))

    def clifford(form):
        result = zeros(4)
        for axes, value in form.items():
            matrix = eye(4)
            for a in axes:
                matrix *= gamma[a]
            result += value * matrix
        return result

    n = {(j,): 1 for j in AXES}
    for a, b, c in INPUTS:
        values = forms(a, b, c)
        assert add((1, values[5]), (-1, values[6])) == wedge(n, contract_n(values[4]))
        # gamma(F) /D lambda: column 5 minus column 1.
        assert (gamma[b] * gamma[c] * gamma[a] - clifford(add((1, values[4]), (-1, values[0])))).applyfunc(expand) == zeros(4)
        # gamma(n wedge i_n F) /D lambda: minus columns 3,4,7.
        even = clifford(wedge(n, {(c,): 1, (b,): -1}))
        assert (even * gamma[a] + clifford(add((1, values[2]), (1, values[3]), (1, values[6])))).applyfunc(expand) == zeros(4)
    assert gamma_n**2 == 4 * eye(4)
    alternation = matrices[4][4:, :]
    assert alternation.rank() == 4
    bianchi_jets = Matrix.hstack(*alternation.nullspace())
    restricted = Matrix.hstack(*((matrix * bianchi_jets).reshape(160, 1)
                                 for matrix in matrices))
    assert restricted.rank() == 6
    expected = zeros(8, 2)
    expected[4, 0] = 1
    expected[5, 1], expected[6, 1] = 1, -1
    assert restricted * expected == zeros(160, 2)
    assert Matrix.hstack(*restricted.nullspace(), expected).rank() == 2
    print('Bianchi kernel: DF column 5 and DF column 6 minus column 7; exactly two.')
    print('Both gluino-EOM Clifford products checked at all 24 derivative/plane labels.')


def full_eom_quotient():
    """Include the independently verified axial cubic in its original trace units."""
    g = symbols('g', real=True)
    unit = eye(17)
    bianchi = [unit[:, 4], unit[:, 5] - unit[:, 6]]
    divergences = [unit[:, j] + unit[:, 8+j] for j in range(8)]
    dirac = [unit[:, 12] - unit[:, 8],
             unit[:, 10] + unit[:, 11] + unit[:, 14]]
    gauge_isotropic = unit[:, 0]  # Its full cubic current is Fierz zero.
    gauge_anisotropic = unit[:, 3] + g**2 * unit[:, 16]
    first = Matrix.hstack(*bianchi, *divergences)
    second = Matrix.hstack(first, *dirac)
    assert first.rank() == 10 and second.rank() == 12
    assert Matrix.hstack(second, gauge_isotropic).rank() == 12
    relations = Matrix.hstack(second, gauge_anisotropic)
    assert relations.rank() == 13
    representatives = unit[:, [1, 2, 7, 16]]
    square = Matrix.hstack(relations, representatives)
    assert square.det() in (-1, 1)

    reduction = zeros(4, 17)
    reduction[0, 1] = 1
    reduction[1, 2] = 1
    reduction[3, 3] = -g**2
    reduction[1, 5] = reduction[1, 6] = -1
    reduction[3, 5] = reduction[3, 6] = g**2
    reduction[2, 7] = 1
    for j in range(8):
        reduction[:, 8+j] = -reduction[:, j]
    reduction[3, 16] = 1
    assert reduction * relations == zeros(4, 13)
    assert reduction * representatives == eye(4)
    # Dropping the anisotropic cubic from its full gauge equation changes
    # the physical quotient: DF4 is not a zero class when g is nonzero.
    assert reduction[:, 3] == Matrix([0, 0, 0, -g**2])
    assert reduction[:, 3] != zeros(4, 1)
    print('Raw derivative placements: 16; physical derivatives after Bianchi: 14.')
    print('Including the allowed cubic: 17 raw columns, 13 independent relations.')
    print('Quotient representatives: DF2, DF3, DF8, original trace cubic; determinant', square.det())
    print('DF4 = -g^2 cubic; DF6 = DF7 = -DF3 + g^2 cubic. The cubic is retained.')


def verify():
    character_checks()
    matrices = covariance_and_independence()
    clifford_and_bianchi(matrices)
    full_eom_quotient()
    print('All exact native S4 derivative-basis and coupled classical-EOM checks passed.')


if __name__ == '__main__':
    verify()
