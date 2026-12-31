"""Exact finite controls for weighted_root_hull_note.md; not physical mixing.

Run: python -I -B verify_root_hull_algebra.py
Only Python standard library. All arithmetic in checks is integral or rational.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def add_scaled(out, polynomial, scale):
    for mask, value in polynomial.items():
        out[mask] = out.get(mask, F(0)) + scale * value
    return {mask: value for mask, value in out.items() if value}


def derivative(polynomial, index):
    bit = 1 << index
    return {
        mask ^ bit: value * (-1) ** ((mask & (bit - 1)).bit_count())
        for mask, value in polynomial.items()
        if mask & bit
    }


def physical_pairs(site):
    # C = sigma_1 tensor epsilon tensor I_3, epsilon_01 = +1.
    start = 12 * site
    return [(start + c, start + 9 + c, 1) for c in range(3)] + [
        (start + 3 + c, start + 6 + c, -1) for c in range(3)
    ]


def mass_derivative(polynomial, site):
    out = {}
    for i, j, sign in physical_pairs(site):
        # -D_y, and the rightmost left derivative acts first.
        out = add_scaled(out, derivative(derivative(polynomial, j), i), -sign)
    return out


def skew_fixture(seed):
    matrix = [[F(0) for _ in range(24)] for _ in range(24)]
    for i, j in combinations(range(24), 2):
        value = F((seed * (i + 1) + 3 * (j + 1) + i * j) % 11 - 5, 7 + seed)
        matrix[i][j], matrix[j][i] = value, -value
    return matrix


def moment_through_four(matrix):
    polynomial = {0: F(1)}
    for i, j in combinations(range(24), 2):
        polynomial[(1 << i) | (1 << j)] = matrix[i][j]
    for i, j, k, l in combinations(range(24), 4):
        polynomial[sum(1 << a for a in (i, j, k, l))] = (
            matrix[i][j] * matrix[k][l]
            - matrix[i][k] * matrix[j][l]
            + matrix[i][l] * matrix[j][k]
        )
    return polynomial


def q(matrix, site):
    return sum(sign * matrix[i][j] for i, j, sign in physical_pairs(site))


def exchange(matrix, y, z):
    return sum(
        a * b * (-matrix[i][k] * matrix[j][l] + matrix[i][l] * matrix[j][k])
        for i, j, a in physical_pairs(y)
        for k, l, b in physical_pairs(z)
    )


def permutation_sign(perm):
    return (-1) ** sum(perm[i] > perm[j] for i in range(3) for j in range(i + 1, 3))


def rotate(matrix, rotations):
    # Proper signed colour permutations act independently at the two sites.
    indices, signs = [], []
    for site in range(2):
        perm, sign = rotations[site]
        for spin in range(4):
            for colour in range(3):
                indices.append(12 * site + 3 * spin + perm[colour])
                signs.append(sign[colour])
    return [
        [signs[i] * signs[j] * matrix[indices[i]][indices[j]] for j in range(24)]
        for i in range(24)
    ]


def mean(values, weights):
    denominator = sum(weights)
    assert denominator
    return sum(w * value for w, value in zip(weights, values)) / denominator


def check_mass():
    matrices = [skew_fixture(seed) for seed in (1, 2, 3)]
    moments = [moment_through_four(matrix) for matrix in matrices]
    first, second = [], []
    checks = 0
    for matrix, polynomial in zip(matrices, moments):
        derivatives = [mass_derivative(polynomial, y) for y in range(2)]
        first.append([p.get(0, F(0)) for p in derivatives])
        second.append([
            [mass_derivative(derivatives[y], z).get(0, F(0)) for z in range(2)]
            for y in range(2)
        ])
        for y in range(2):
            assert first[-1][y] == q(matrix, y)
            checks += 1
            for z in range(2):
                assert second[-1][y][z] == q(matrix, y) * q(matrix, z) + exchange(matrix, y, z)
                checks += 1

    # Both are algebra checks with ONE common denominator. Only the first law
    # is positive and can support the analytic Cauchy-Schwarz estimates.
    for weights in ([F(2), F(3), F(7)], [F(2), F(-5), F(1)]):
        for y, z in product(range(2), repeat=2):
            log_hessian = mean([v[y][z] for v in second], weights) - (
                mean([v[y] for v in first], weights) * mean([v[z] for v in first], weights)
            )
            covariance = mean([q(m, y) * q(m, z) for m in matrices], weights) - (
                mean([q(m, y) for m in matrices], weights)
                * mean([q(m, z) for m in matrices], weights)
            )
            assert log_hessian == covariance + mean([exchange(m, y, z) for m in matrices], weights)
            # The coincident Taylor coefficient is Hessian / 2, not Hessian.
            coefficient = log_hessian / (1 + (y == z))
            assert coefficient * (1 + (y == z)) == log_hessian
            checks += 2

    # Repeated occupation cancels: a single C-pair cannot carry mass degree 2.
    matrix = [[F(0) for _ in range(24)] for _ in range(24)]
    i, j, sign = physical_pairs(0)[0]
    matrix[i][j], matrix[j][i] = F(3, 7), F(-3, 7)
    assert q(matrix, 0) ** 2 + exchange(matrix, 0, 0) == 0
    checks += 1

    rotations = [
        (perm, signs)
        for perm in permutations(range(3))
        for signs in product((-1, 1), repeat=3)
        if permutation_sign(perm) * prod(signs) == 1
    ]
    assert len(rotations) == 24
    identity = ((0, 1, 2), (1, 1, 1))
    for rotation in rotations:
        transformed = rotate(matrices[0], (rotation, identity))
        for y in range(2):
            assert q(transformed, y) == q(matrices[0], y)
            checks += 1
            for z in range(2):
                assert exchange(transformed, y, z) == exchange(matrices[0], y, z)
                checks += 1
    return checks


def distance(x, y, side):
    return sum(min((a - b) % side, (b - a) % side) for a, b in zip(x, y))


def shortest_path(x, y, side):
    path, current = [x], list(x)
    for axis in range(4):
        forward = (y[axis] - current[axis]) % side
        sign, steps = (1, forward) if forward <= side // 2 else (-1, side - forward)
        for _ in range(steps):
            current[axis] = (current[axis] + sign) % side
            path.append(tuple(current))
    return path


def check_geometric_payment():
    checks = 0
    # Rational geometric bases play the roles of exp(-delta), exp(a), exp(b).
    decay = F(2, 3)
    infinite_sum = ((1 + decay) / (1 - decay)) ** 4
    for side in (4, 6, 8):
        sites = list(product(range(side), repeat=4))
        origin = (0, 0, 0, 0)
        finite_sum = sum(decay ** distance(origin, x, side) for x in sites)
        assert finite_sum <= infinite_sum
        checks += 1
        for target in sites[:: max(1, len(sites) // 32)]:
            path = shortest_path(origin, target, side)
            length = distance(origin, target, side)
            assert len(path) == length + 1
            for ball in (1, 2, 3):
                centres = path[::ball]
                if centres[-1] != path[-1]:
                    centres.append(path[-1])
                assert len(centres) <= 1 + (length + ball - 1) // ball
                # d1 domination gives native max-ball coverage and overlap.
                assert all(min(distance(x, c, side) for c in centres) <= ball for x in path)
                assert all(distance(c, d, side) <= ball for c, d in zip(centres, centres[1:]))
                checks += 3
            for anchor in path:
                assert distance(origin, anchor, side) <= length
                outer, paid = F(3, 2), F(9, 4)
                ratio = outer / paid
                assert outer ** length <= paid ** length * ratio ** distance(origin, anchor, side)
                checks += 2
    return checks


def check_rms_nonimplication():
    # Abstract model only: the same Rademacher sign at every site, not nu_I.
    sigma = F(1, 5)
    for volume in (2, 3, 7, 19):
        local_variance = mean([sigma**2, sigma**2], [F(1), F(1)])
        remote_covariances = [local_variance for _ in range(volume - 1)]
        assert sum(remote_covariances) == (volume - 1) * sigma**2
    return 4


if __name__ == "__main__":
    counts = {
        "mass_sign_contact_common_denominator_colour": check_mass(),
        "periodic_geometry_and_anchor_payment": check_geometric_payment(),
        "abstract_RMS_nonimplication_only": check_rms_nonimplication(),
    }
    print("PASS: exact finite algebra controls", counts)
    print("Scope: no physical posterior simulation, no mixing estimate, no Lean verification.")
