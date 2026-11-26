"""Exact parity compressions with orthogonal links and an enclosed forest rate."""

from fractions import Fraction
from itertools import product

import numpy as np


def adjacency(links, vector):
    result = np.zeros_like(vector)
    for axis, link in enumerate(links):
        right = np.roll(vector, -1, axis=axis)
        result += np.einsum("...ij,...j->...i", link, right)
        reverse = np.einsum("...ji,...j->...i", link, vector)
        result += np.roll(reverse, 1, axis=axis)
    return result


def parity_check():
    rng = np.random.default_rng(2677)
    side = 8
    shape = (side,) * 4
    links = []
    for _ in range(4):
        swap = rng.integers(0, 2, shape)
        signs = 2 * rng.integers(0, 2, (*shape, 2)) - 1
        link = np.empty((*shape, 2, 2), dtype=np.int64)
        for i in range(2):
            link[..., i, i] = (1 - swap) * signs[..., i]
            link[..., i, 1-i] = swap * signs[..., i]
        links.append(link)
    two_step = [link @ np.roll(link, -1, axis=axis) for axis, link in enumerate(links)]
    for parity in product(range(2), repeat=4):
        subset = tuple(slice(bit, None, 2) for bit in parity)
        source = np.zeros((*shape, 2), dtype=np.int64)
        source[subset] = rng.integers(-5, 6, source[subset].shape)
        folded = adjacency(links, adjacency(links, source))[subset]
        predicted = 8 * source[subset] + adjacency([u[subset] for u in two_step], source[subset])
        assert np.array_equal(folded, predicted)


def exponential_bounds(x):
    # The first omitted Taylor term dominates its tail with the stated geometric factor.
    last = total = Fraction(1)
    for k in range(1, 41):
        last *= x / k
        total += last
    assert 0 < x < 42
    return total, total + last * x / 41 / (1 - x / 42)


def rate_check():
    u = Fraction(4777, 10000)
    x = 2 / u
    old_lower, _ = exponential_bounds(6 * (1 - 1 / x))
    _, new_upper = exponential_bounds(12 * (1 - 1 / x))
    assert 8**2 - 8 == 56 and 56**2 - 8 == 3128
    assert old_lower > x**6 / 56
    assert new_upper < x**12 / 3128
    return u


if __name__ == "__main__":
    parity_check()
    print("All 16 parity compressions passed with integer orthogonal links.")
    print("The depth-two forest rate is strictly negative at", rate_check())
