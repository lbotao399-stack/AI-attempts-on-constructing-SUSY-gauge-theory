"""Exact checks of the spatial determinant, singlet counts and canonical normalization."""

from itertools import combinations, product
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import json

from sympy import Matrix, Rational, diag, eye, zeros


def spatial_determinants():
    sites = list(product(range(2), repeat=3))
    turns = [eye(3), Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]]),
             Matrix([[0, 0, 1], [0, 1, 0], [-1, 0, 0]]),
             Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]])]
    count = 0
    for field in (False, True):
        for signs in product((-1, 1), repeat=3):
            hopping = zeros(24)
            for row, x in enumerate(sites):
                for direction in range(3):
                    y = list(x)
                    y[direction] ^= 1
                    col = sites.index(tuple(y))
                    sign = signs[direction] if x[direction] else 1
                    link = turns[(row + 1 + 2 * direction) % 4] if field else eye(3)
                    a, b = slice(3 * row, 3 * row + 3), slice(3 * col, 3 * col + 3)
                    hopping[a, b] += sign * link / 2
                    hopping[b, a] += sign * link.T / 2
            for m in (Rational(-1, 4), 0, Rational(1, 2)):
                matrix = (4 + m) * eye(24) - hopping
                free = 1
                for momentum in sites:
                    free *= (4 + m - sum((-1)**p for p in momentum))**3
                actual = matrix.det(method="domain-ge")
                assert actual >= free > 0
                if not field and signs == (1, 1, 1):
                    assert actual == free
                count += 1
    return count


def singlet_counts():
    generators = []
    for axis in range(3):
        generator = zeros(3)
        i, j = (axis + 1) % 3, (axis + 2) % 3
        generator[i, j], generator[j, i] = -1, 1
        generators.append(diag(generator, generator))
    counts = []
    for degree in range(7):
        basis = list(combinations(range(6), degree))
        actions = []
        for generator in generators:
            action = zeros(len(basis))
            for col, original in enumerate(basis):
                for slot, i in enumerate(original):
                    for j in range(6):
                        if not generator[j, i] or j in original:
                            continue
                        moved = list(original)
                        moved[slot] = j
                        inversions = sum(a > b for a, b in combinations(moved, 2))
                        row = basis.index(tuple(sorted(moved)))
                        action[row, col] += (-1)**inversions * generator[j, i]
            actions.append(action)
        counts.append(len(basis) - Matrix.vstack(*actions).rank())
    assert counts == [1, 0, 1, 4, 1, 0, 1]
    return counts


def three_hole_checks():
    # Two spatial fibers joined by a single oriented bond; all basis signs are global.
    rotation = Matrix([[Rational(3, 5), Rational(-4, 5), 0],
                       [Rational(4, 5), Rational(3, 5), 0], [0, 0, 1]])
    vectors = {}
    for site, spins in product(range(2), product(range(2), repeat=3)):
        modes = tuple(6 * site + 3 * spin + color for color, spin in enumerate(spins))
        reorder = sum(left > right for left, right in combinations(modes, 2))
        holes = tuple(sorted(modes))
        complement = tuple(i for i in range(12) if i not in holes)
        hodge = sum(i - position for position, i in enumerate(holes))
        vectors.setdefault((site, sum(spins)), []).append((complement, (-1)**(reorder + hodge)))
    checked = 0
    for seam in (1, -1):
        diagonal = Rational(15, 4)
        bond = -Rational(seam, 2) * diag(rotation, rotation)
        matrix = diagonal * eye(12)
        matrix[:6, 6:] = bond
        matrix[6:, :6] = bond.T
        determinant, covariance = matrix.det(), matrix.inv()
        # Test the 9-particle complementary matrix, using its 9-by-9 minors directly.
        for (x, j), source in vectors.items():
            for (y, k), target in vectors.items():
                value = sum(determinant * a * b * covariance.extract(rows, cols).det(method="domain-ge")
                            for rows, a in source for cols, b in target)
                coefficient = diagonal**3 if x == y else (-Rational(seam, 2))**3
                assert value == (len(source) * coefficient if j == k else 0)
                checked += 1
    return checked


def normalization_checks():
    path = Path(__file__).with_name("check_saturated_face_minor.py")
    spec = spec_from_file_location("exact_skew", path)
    exact = module_from_spec(spec)
    spec.loader.exec_module(exact)
    # Half-turn spatial links have zero pairing but need not commute between slices.
    axis = Matrix([Rational(3, 5), Rational(4, 5), 0])
    half_turn = 2 * axis * axis.T - eye(3)
    spatial = [eye(3), diag(1, -1, -1), half_turn]
    temporal = [exact.rotation(0, Rational(3, 5), Rational(4, 5)),
                exact.rotation(1, Rational(5, 13), Rational(12, 13)),
                exact.rotation(2, Rational(7, 25), Rational(24, 25))]
    count = 0
    for nt in (1, 2, 3):
        for m in (Rational(-1, 4), 0, Rational(1, 2)):
            # Only one of three spatial links is varied on this one-site test.
            matrices = [(2 + m) * eye(3) - spatial[t] for t in range(nt)]
            q = diag(*matrices)
            circle = eye(3)
            determinant = 1
            for t, matrix in enumerate(matrices):
                sign = -1 if t == nt - 1 else 1
                other = (t + 1) % nt
                a, b = slice(3 * t, 3 * t + 3), slice(3 * other, 3 * other + 3)
                q[a, b] -= sign * temporal[t]
                circle *= matrix.inv() * temporal[t]
                determinant *= matrix.det()
            assert q.det() == determinant * (eye(3) + circle).det()
            full_dirac = diag(q, q, q.T, q.T)
            half = 6 * nt
            charge = zeros(2 * half)
            charge[:half, half:] = eye(half)
            charge[half:, :half] = -eye(half)
            direct = exact.pfaffian(charge * full_dirac) / exact.pfaffian(charge)
            canonical = determinant**2 * (eye(3) + circle).det()**2
            assert direct == canonical
            hopping_scale = Rational(1) / (4 + m)
            direct_hop = exact.pfaffian(hopping_scale * charge * full_dirac) / exact.pfaffian(charge)
            assert direct_hop == hopping_scale**(6 * nt) * canonical
            count += 1
    return count


if __name__ == "__main__":
    print(json.dumps({"spatial_determinants": spatial_determinants(),
                      "local_singlet_multiplicities": singlet_counts(),
                      "three_hole_compression_entries": three_hole_checks(),
                      "canonical_and_hopping_pfaffian_pairs": normalization_checks()},
                     sort_keys=True))
