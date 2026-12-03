"""Exact finite controls for the restricted compact-source and contact estimates."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def permutation_matrix(perm, signs):
    return [[signs[i] if perm[i] == j else 0 for j in range(3)] for i in range(3)]


def thermal_bins():
    transfer = [[4, 1, 3], [1, 4, -3], [3, -3, 9]]
    square = matmul(transfer, transfer)
    cube = matmul(square, transfer)
    fourth = matmul(square, square)
    partition = sum(fourth[i][i] for i in range(3))
    assert partition == 16339
    unequal = [transfer[i][j] * cube[j][i] for i, j in product(range(3), repeat=2)]
    assert sum(unequal) == partition and sorted(x for x in unequal if x < 0) == [-86, -86]
    assert sum(map(abs, unequal)) == 16683
    words = []
    for perm, signs in product(permutations(range(3)), product((-1, 1), repeat=3)):
        mark = permutation_matrix(perm, signs)
        words.append(matmul(matmul(transfer, mark), transfer))
    for a, b in product(words, repeat=2):
        masses = [a[i][j] * b[j][i] for i, j in product(range(3), repeat=2)]
        price_a = sum(x*x for row in a for x in row)
        price_b = sum(x*x for row in b for x in row)
        assert sum(map(abs, masses))**2 <= price_a * price_b <= partition**2
    return len(words)**2


def ap_mass_coefficients():
    # w=(1+m+s)(1+m+t), two-site AP Wilson Pfaffian (w-1)^p(w+1)^(6-p).
    tested = 0
    for mass, p in product(map(Fraction, ("0", "1/2592", "1/5", "1", "8")), (0, 4)):
        x = 1 + mass
        coefs = [
            sum(comb(p, i) * (-1)**(p-i) * comb(6-p, k-i)
                for i in range(p+1) if 0 <= k-i <= 6-p)
            for k in range(7)
        ]
        vacuum = sum(c * x**(2*k) for k, c in enumerate(coefs))
        for i, j in product(range(7), repeat=2):
            coeff = sum(coefs[k] * comb(k, i) * comb(k, j) * x**(2*k-i-j)
                        for k in range(max(i, j), 7))
            lower = vacuum * comb(6, i) * comb(6, j) / (mass+8)**(i+j)
            assert coeff >= lower
            tested += 1
    return tested


def rescaling_contacts():
    # Twelve coordinates model two six-coordinate groups here. The polynomial
    # mechanism is independent of group dimension. The Wilson site has twelve.
    size = 12
    sites = tuple(i // 6 for i in range(size))
    weights = (Fraction(2, 3), Fraction(5, 4))
    scaling = [weights[y] for y in sites]
    supports_checked = 0
    singular_marks = 0
    for singular in (False, True):
        def entry(i, j):
            if singular and (i < 2 or j < 2):
                return 0
            return (13*i + 7*j + i*j) % 11 - 5

        @lru_cache(maxsize=None)
        def pf(mask, scaled):
            if not mask:
                return Fraction(1)
            if len(mask) % 2:
                return Fraction(0)
            i, *tail = mask
            result = Fraction(0)
            for slot, j in enumerate(tail):
                a = entry(i, j)
                if scaled:
                    a *= scaling[i] * scaling[j]
                result += (-1)**slot * a * pf(tuple(tail[:slot] + tail[slot+1:]), scaled)
            return result

        universe = tuple(range(size))
        det_scale = weights[0]**6 * weights[1]**6
        for r in range(size+1):
            for inserted in combinations(universe, r):
                rest = tuple(i for i in universe if i not in inserted)
                raw = pf(rest, False)
                pulled = raw
                for i in inserted:
                    pulled /= scaling[i]
                assert pf(rest, True) == det_scale * pulled
                if singular and raw and r:
                    singular_marks += 1
                supports_checked += 1
        if singular:
            assert pf(universe, False) == 0

    # Mixed field-rescaling derivatives evaluated in the square-free source ring.
    # Multiplying factors exp(-Σ eps_j h_j(z)) at the gluino slots is
    # independent from enumerating the graph attachments on the right of (1).
    attachments = 0
    for r in range(5):
        positions = [j % 2 for j in range(r)]
        for h in range(5):
            tests = [((2+i), (3-2*i)) for i in range(h)]
            polynomial = {0: 1}
            for y in positions:
                for i, test in enumerate(tests):
                    bit = 1 << i
                    for mask, coef in list(polynomial.items()):
                        if not mask & bit:
                            other = mask | bit
                            polynomial[other] = polynomial.get(other, 0) - test[y] * coef
            expected = 0
            for target in product(range(r), repeat=h):
                coefficient = (-1)**h
                for i, slot in enumerate(target):
                    coefficient *= tests[i][positions[slot]]
                expected += coefficient
            assert polynomial.get((1 << h)-1, 0) == expected
            attachments += 1
    assert singular_marks > 0
    return supports_checked, singular_marks, attachments


def mixed_depths():
    checked = 0
    for j, k in product(range(10), repeat=2):
        # Remove the common irrational power from the cross-depth coefficient.
        low = min(j, k)
        covariance = sum(Fraction(1, 3**(low-i+1)) for i in range(1, low+1))
        assert covariance == (1 - Fraction(1, 3**low)) / 2
        a = Fraction(1, 27)
        resolution = a * 3**low
        mass = Fraction(7, 27)
        explicit = resolution * (Fraction(1, 3**low) / mass + covariance)
        assert explicit == a/mass + (resolution-a)/2
        checked += 1
    return checked


if __name__ == "__main__":
    print("Antipodal marked word pairs:", thermal_bins(),
          "; unequal-arc TV = 16683/16339")
    print("Unnormalized AP mass coefficients including zero mass:", ap_mass_coefficients())
    checked, nonzero, derivatives = rescaling_contacts()
    print("Rescaled Pfaffian minors:", checked, "; nonzero singular-fixture marks:", nonzero,
          "; mixed contact graph identities:", derivatives)
    print("Mixed-depth geometric covariances and row prices:", mixed_depths())
