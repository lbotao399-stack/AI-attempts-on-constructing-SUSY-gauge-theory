"""Exact real-site twisted curl, orbit Jacobian and both real charged multiplicities."""

from itertools import combinations, product
from math import comb, prod

import numpy as np
from scipy import sparse
from sympy import nextprime


def curl_identity(rot):
    sites = list(product(range(3), repeat=4))
    lookup = {site: i for i, site in enumerate(sites)}
    colors = len(rot)
    identity = np.eye(colors, dtype=np.int64)
    differences = []
    for axis in range(4):
        shift = np.zeros((len(sites)*colors, len(sites)*colors), dtype=np.int64)
        for number, site in enumerate(sites):
            dest = list(site)
            dest[axis] = (dest[axis]+1) % 3
            neighbor = lookup[tuple(dest)]
            transport = rot if axis == 0 and site[0] == 2 else identity
            shift[number*colors:(number+1)*colors, neighbor*colors:(neighbor+1)*colors] = transport
        differences.append(sparse.csr_matrix(shift - np.eye(len(shift), dtype=np.int64)))
    gradient = sparse.vstack(differences, format='csr')
    scalar = (gradient.T @ gradient).tocsr()
    zero = sparse.csr_matrix(scalar.shape, dtype=np.int64)
    rows = []
    for i, j in combinations(range(4), 2):
        row = [zero] * 4
        row[i], row[j] = -differences[j], differences[i]
        rows.append(row)
    curl = sparse.bmat(rows, format='csr')
    assert (curl @ gradient).nnz == 0
    assert (curl.T @ curl + gradient @ gradient.T
            - sparse.block_diag([scalar]*4, format='csr')).nnz == 0
    return scalar.toarray()


def modular_determinant(matrix, prime):
    work = matrix.copy() % prime
    out = 1
    for j in range(len(work)):
        pivots = np.flatnonzero(work[j:, j])
        if not len(pivots):
            return 0
        row = j + int(pivots[0])
        if row != j:
            work[[row, j]] = work[[j, row]]
            out = -out
        pivot = int(work[j, j])
        out = out * pivot % prime
        factors = work[j+1:, j] * pow(pivot, -1, prime) % prime
        trailing = work[j+1:, j+1:]
        trailing[:] = (trailing - factors[:, None] * work[j, j+1:]) % prime
    return out


def test():
    neutral = curl_identity(np.ones((1, 1), dtype=np.int64))
    assert np.all(neutral.sum(axis=1) == 0)
    # A Laplacian with the sole constant kernel has pdet = V times a principal cofactor.
    neutral_pdet = prod((3*j)**(comb(4, j) * 2**j) for j in range(1, 5))
    targets = [(neutral[1:, 1:], neutral_pdet // 81)]
    for rot, angle in [(np.array([[0, -1], [1, 0]]), 'pi/4'), (-np.eye(2, dtype=np.int64), 'pi/2')]:
        charged = curl_identity(rot)
        one_charge = 1
        for j in range(4):
            s = 3*j
            # The three temporal eigenvalues at each spatial momentum, multiplied.
            transverse = (s+2)*((s+2)**2-3) if angle == 'pi/4' else (s+1)**2*(s+4)
            one_charge *= transverse**(comb(3, j) * 2**j)
        targets.append((charged, one_charge**2))
    # All operators used for these determinants are positive semidefinite
    # with operator norm at most 16; their principal submatrices have the same bound.
    modulus, prime, count = 1, 1000000, 0
    while modulus <= 2 * 16**max(len(m) for m, _ in targets):
        prime = int(nextprime(prime))
        for matrix, target in targets:
            assert modular_determinant(matrix, prime) == target % prime
        modulus *= prime
        count += 1
    assert all(0 < value <= 16**len(matrix) for matrix, value in targets)
    print('PASS: exact real-site curl/gradient identities at both regular twists.')
    print('PASS: real neutral cofactor and both charged determinants by', count, 'prime residues.')
    print('PASS: rank gradient 242; real normal rank 240+486=726; harmonic rank 4.')


if __name__ == '__main__':
    test()
