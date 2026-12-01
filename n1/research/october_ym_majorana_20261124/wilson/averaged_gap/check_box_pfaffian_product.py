"""Exact containment, Wilson trace and oriented local determinant-product checks."""

from itertools import product

import numpy as np


def windows(period, depth):
    count = period // depth
    start = 0
    intervals = []
    for index in range(count):
        size = period//count + int(index < period % count)
        end = start + size
        overlap = {(end+j) % period for j in range(depth)}
        intervals.extend(((set(range(start, end)) | overlap, 1), (overlap, -1)))
        start = end
    assert start == period
    return intervals


def check_intervals():
    count = 0
    for period in range(12, 80):
        for depth in range(1, period//4+1):
            intervals = windows(period, depth)
            assert sum(len(region) for region, _ in intervals) <= 3*period
            assert sum(sign*len(region) for region, sign in intervals) == period
            for length in range(1, depth+2):
                for start in range(period):
                    walk = {(start+j) % period for j in range(length)}
                    assert sum(sign for region, sign in intervals if walk <= region) == 1
                    count += 1
    return count


def fixture(period):
    # Two active directions, real invariant Wilson spin doublet and original
    # adjoint color. We multiply hopping by two to make all entries integers.
    spin = np.eye(2, dtype=np.int64)
    gamma = (np.diag([1, -1]), np.array([[0, 1], [1, 0]]))
    color = np.eye(3, dtype=np.int64)
    permutations = [np.roll(color, k, axis=0) for k in range(3)]
    diagonal = [np.diag(signs) for signs in product((-1, 1), repeat=3) if np.prod(signs) == 1]
    rotations = [p @ s for p, s in product(permutations, diagonal)]
    rng = np.random.default_rng(149)
    hopping = np.zeros((6*period**2, 6*period**2), dtype=np.int64)
    for t, x in product(range(period), repeat=2):
        start = 6*(t*period+x)
        for axis, (neighbor_t, neighbor_x) in enumerate((((t+1) % period, x), (t, (x+1) % period))):
            end = 6*(neighbor_t*period+neighbor_x)
            rot = rotations[rng.integers(len(rotations))]
            if axis == 0 and t == period-1:
                rot = -rot
            hopping[start:start+6, end:end+6] += np.kron(spin-gamma[axis], rot)
            hopping[end:end+6, start:start+6] += np.kron(spin+gamma[axis], rot).T
    return hopping


def determinant_near_identity(hopping, prime, modulus):
    # Each leading pivot is one modulo prime; elimination needs no division
    # by a nonunit in the ring Z/(prime^8).
    size = len(hopping)
    matrix = (np.eye(size, dtype=np.int64)-prime*hopping) % modulus
    result = 1
    for i in range(size):
        pivot = int(matrix[i, i])
        assert pivot % prime == 1
        result = result*pivot % modulus
        column = (matrix[i+1:, i]*pow(pivot, -1, modulus)) % modulus
        matrix[i+1:, i+1:] = (matrix[i+1:, i+1:]-np.outer(column, matrix[i, i+1:])) % modulus
    return result


def pfaffian_from_determinant(det, prime, digits):
    # The oriented Pfaffian of I at hopping zero is one. Its square is
    # the determinant, so this lifts its unique value congruent to one.
    root = 1
    for degree in range(2, digits+1):
        modulus = prime**degree
        root = (root+(det-root**2)*pow(2*root, -1, modulus)) % modulus
    assert root*root % (prime**digits) == det
    return root


def traces(hopping, prime, order):
    power = np.eye(len(hopping), dtype=np.int64)
    result = []
    for _ in range(order):
        power = (power @ hopping) % prime
        result.append(int(np.trace(power)) % prime)
    return np.array(result)


def check_box_product(prime):
    period, depth, digits = 7, 1, 8
    hopping = fixture(period)
    modulus = prime**digits
    full_pfaffian = pfaffian_from_determinant(determinant_near_identity(hopping, prime, modulus), prime, digits)
    full_traces = traces(hopping, prime, 2*depth+4)
    product_pfaffian = 1
    summed_traces = np.zeros_like(full_traces)
    intervals = windows(period, depth)
    for (times, time_sign), (sites, space_sign) in product(intervals, repeat=2):
        coordinates = np.array([6*(t*period+x)+j for t, x, j in product(sorted(times), sorted(sites), range(6))])
        restricted = hopping[np.ix_(coordinates, coordinates)]
        sign = time_sign*space_sign
        factor = pfaffian_from_determinant(determinant_near_identity(restricted, prime, modulus), prime, digits)
        product_pfaffian = product_pfaffian*pow(factor, sign, modulus) % modulus
        summed_traces += sign*traces(restricted, prime, len(full_traces))
    difference = (full_traces-summed_traces) % prime
    assert np.all(difference[:-1] == 0)
    ratio = full_pfaffian*pow(product_pfaffian, -1, modulus) % modulus
    assert (ratio-1) % (prime**(2*depth+4)) == 0
    return int(difference[-1]), (ratio-1) % modulus


if __name__ == "__main__":
    print(f"{check_intervals()} periodic interval containment identities")
    results = [check_box_product(p) for p in (5, 7)]
    assert any(trace and ratio for trace, ratio in results)
    for prime, (trace, ratio) in zip((5, 7), results):
        print(f"prime {prime}: 196 labeled factors; first five traces match, sixth difference {trace}; "
              f"oriented product ratio minus one is {ratio} modulo {prime}^8")
