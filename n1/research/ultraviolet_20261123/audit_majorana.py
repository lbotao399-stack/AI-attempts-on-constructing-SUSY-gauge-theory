"""Independent exact replay of the signed-background certificate.

Builds adjoint rotations from vector algebra and eliminates Pfaffians
from the last pair, independently of the author's first-pair algorithm.
"""

import json
import sympy as sp
from sympy.polys.domains import QQ_I


def adjoint_rotation(quaternion):
    w, x, y, z = map(sp.Integer, quaternion)
    v = sp.Matrix([x, y, z])
    cross = sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    return ((w*w - v.dot(v))*sp.eye(3) + 2*v*v.T + 2*w*cross)/(w*w + v.dot(v))


sigma1 = sp.Matrix([[0, 1], [1, 0]])
sigma2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
sigma3 = sp.diag(1, -1)
gamma0 = sp.kronecker_product(sigma1, sp.eye(2))
gammas = [sp.kronecker_product(sigma2, sigma) for sigma in (sigma1, sigma2, sigma3)]
charge = gammas[1]*gamma0


def slab_matrix(quaternions, kappa):
    count = len(quaternions)
    operator = sp.eye(12*count)
    for time, links in enumerate(quaternions):
        local = sp.zeros(12)
        for gamma, quaternion in zip(gammas, links):
            rotation = adjoint_rotation(quaternion)
            assert rotation*rotation.T == sp.eye(3)
            assert rotation.det() == 1
            local += -kappa*sp.kronecker_product(sp.eye(4), rotation+rotation.T)
            local += kappa*sp.kronecker_product(gamma, rotation-rotation.T)
        block = slice(12*time, 12*(time+1))
        operator[block, block] += local
        if time:
            previous = slice(12*(time-1), 12*time)
            operator[previous, block] = -kappa*sp.kronecker_product(sp.eye(4)-gamma0, sp.eye(3))
            operator[block, previous] = -kappa*sp.kronecker_product(sp.eye(4)+gamma0, sp.eye(3))
    return sp.kronecker_product(sp.eye(count), charge, sp.eye(3))*operator


def last_pair_pfaffian(matrix):
    assert matrix == -matrix.T
    entries = [[QQ_I.from_sympy(value) for value in row] for row in matrix.tolist()]
    result = QQ_I.one
    while entries:
        size = len(entries)
        pivot_index = next((i for i in range(size-1) if entries[i][-1]), None)
        if pivot_index is None:
            return sp.Integer(0)
        if pivot_index != size-2:
            entries[pivot_index], entries[-2] = entries[-2], entries[pivot_index]
            for row in entries:
                row[pivot_index], row[-2] = row[-2], row[pivot_index]
            result = -result
        pivot = entries[-2][-1]
        result *= pivot
        reduced = [[QQ_I.zero for _ in range(size-2)] for _ in range(size-2)]
        for i in range(size-2):
            for j in range(i+1, size-2):
                value = entries[i][j] + (entries[i][-1]*entries[j][-2]-entries[i][-2]*entries[j][-1])/pivot
                reduced[i][j] = value
                reduced[j][i] = -value
        entries = reduced
    return QQ_I.to_sympy(result)


background = [
    [(20, 2, 0, -1), (20, -1, -3, 1), (20, -2, 0, -1)],
    [(20, 0, -1, 1), (20, 0, 1, 3), (20, 1, 1, 0)],
]
assert last_pair_pfaffian(charge) == -1
assert last_pair_pfaffian(slab_matrix(background, sp.Integer(0))) == 1
operator = slab_matrix(background, sp.Rational(83, 500))
pfaffian = last_pair_pfaffian(operator)
expected = -sp.Rational(
    220971956323202198937139040911795322960363162791,
    743251481933334731580455638468265533447265625000000000000,
)
assert pfaffian == expected
assert operator.det(method="domain-ge") == pfaffian**2

same_half = slab_matrix([background[0], background[0]], sp.Rational(83, 500))
half = slab_matrix([background[0]], sp.Rational(83, 500))
assert last_pair_pfaffian(half) < 0
assert last_pair_pfaffian(same_half) >= last_pair_pfaffian(half)**2

print(json.dumps({
    "independent_rotation_construction": True,
    "independent_last_pair_pfaffian_elimination": True,
    "canonical_charge_pfaffian": "-1",
    "even_slab_zero_hopping_pfaffian": "1",
    "quoted_negative_fraction_reproduced": True,
    "pfaffian_square_matches_exact_determinant": True,
    "reflected_pair_bound_at_83_over_500": True,
}, indent=2))
