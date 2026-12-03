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


def log_mass_floor():
    # Upper bound exp(1/2) through degree two plus a geometric tail from 3!.
    q = Fraction
    assert 1 + q(1, 2) + q(1, 8) + q(1, 48) / (1-q(1, 8)) < q(5, 3)
    assert q(22, 7) / 512 < q(1, 12)**2
    assert q(1, 64) + q(1, 12) < q(1, 10)
    low_zone = 6 * q(5, 3) * q(1, 10)**3
    xmin, xmax = 1 - q(1, 2592), 1 + q(1, 2592)
    target = (xmin/40 - low_zone) / (128*xmax + 1)
    assert low_zone == q(1, 100)
    assert xmin/40 - low_zone > q(1, 75)
    assert 128*xmax+1 < 130
    assert target > q(1, 9750) > q(1, 10000)
    return target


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


def contractive_block_fixture():
    # Each level has two real colors and two spin entries, with charge matrix J.
    # Scale chi_j by 3^(j/2) so all covariance blocks in this fixture are rational.
    q = Fraction
    one = [[1, 0], [0, 1]]
    lower = [[q(1, 3), 0], [0, 1]]
    upper = [[q(1, 2), q(1, 2)], [0, q(1, 2)]]
    stages = [lower, upper]
    assert matmul(lower, upper) != matmul(upper, lower)
    transports = [[one]]
    for stage in stages:
        transports.append([matmul(stage, previous) for previous in transports[-1]] + [one])

    def transpose(matrix):
        return [list(col) for col in zip(*matrix)]

    def add(a, b):
        return [[u+v for u, v in zip(row_a, row_b)] for row_a, row_b in zip(a, b)]

    cov = [[None]*3 for _ in range(3)]
    cov[0][0] = [[1, 0], [0, q(1, 2)]]
    for j, stage in enumerate(stages, 1):
        for i in range(j):
            cov[i][j] = matmul(cov[i][j-1], transpose(stage))
            cov[j][i] = transpose(cov[i][j])
        noise = [[3**(j-1)*v for v in row] for row in one]
        cov[j][j] = add(matmul(stage, matmul(cov[j-1][j-1], transpose(stage))), noise)
    blocks = []
    for j, k in product(range(3), repeat=2):
        direct = [[0, 0], [0, 0]]
        for h in range(min(j, k)+1):
            metric = cov[0][0] if h == 0 else [[3**(h-1)*v for v in row] for row in one]
            direct = add(direct, matmul(transports[j][h], matmul(metric, transpose(transports[k][h]))))
        assert direct == cov[j][k]
        blocks.append(direct)
    charge = [[0, 1], [-1, 0]]
    modes = list(product(range(3), range(2), range(2)))

    @lru_cache(maxsize=None)
    def minor(indices):
        if not indices:
            return 1
        i, *tail = indices
        j, color, spin = modes[i]
        value = 0
        for pos, idx in enumerate(tail):
            k, color2, spin2 = modes[idx]
            entry = blocks[3*j+k][color][color2]*charge[spin][spin2]
            value += (-1)**pos * entry * minor(tuple(tail[:pos]+tail[pos+1:]))
        return value

    tested = 0
    for r in range(0, len(modes)+1, 2):
        for indices in combinations(range(len(modes)), r):
            bound_square = 1
            for i in indices:
                j, color, _ = modes[i]
                bound_square *= sum((1 if h == 0 else 3**(h-1)) * sum(v*v for v in matrix[color])
                                    for h, matrix in enumerate(transports[j]))
            assert minor(indices)**2 <= bound_square
            tested += 1
    return tested


if __name__ == "__main__":
    print("Antipodal marked word pairs:", thermal_bins(),
          "; unequal-arc TV = 16683/16339")
    print("Unnormalized AP mass coefficients including zero mass:", ap_mass_coefficients())
    checked, nonzero, derivatives = rescaling_contacts()
    print("Rescaled Pfaffian minors:", checked, "; nonzero singular-fixture marks:", nonzero,
          "; mixed contact graph identities:", derivatives)
    print("Mixed-depth geometric covariances and row prices:", mixed_depths())
    print("Mixed-depth noncoisometric fixture, all even Pfaffian minors:", contractive_block_fixture())
    print("All-coupling log-mass Hessian floor exceeds:", log_mass_floor(), "> 1/10000")
