"""Finite word replay and normalized adjoint-attenuation derivative checks."""

from fractions import Fraction
from itertools import product

import numpy as np
from scipy.integrate import quad
from scipy.special import ive


def walk(start, displacements, size):
    x = list(start)
    word = []
    for axis, units in enumerate(displacements):
        for _ in range(units):
            word.append((tuple(x), axis, 1))
            x[axis] = (x[axis] + 1) % size
    return word, tuple(x)


def inverse(word):
    return [(x, axis, -sign) for x, axis, sign in reversed(word)]


def reduce_word(word):
    reduced = []
    for x, axis, sign in word:
        if reduced and reduced[-1] == (x, axis, -sign):
            reduced.pop()
        else:
            reduced.append((x, axis, sign))
    return reduced


def path(root, axis, offset, size):
    directions = [0] * 4
    directions[axis] = 3
    source, x = walk(root, offset, size)
    mid, y = walk(x, directions, size)
    _, target = walk(root, directions, size)
    target_word, target_endpoint = walk(target, offset, size)
    assert y == target_endpoint
    return source + mid + inverse(target_word), source + target_word


def check_words():
    cases = 0
    for size in (6, 9, 12):
        for root in product((0, size - 3), repeat=4):
            for axis in range(4):
                paths = {r: path(root, axis, r, size) for r in product(range(3), repeat=4)}
                pos = list(root)
                if axis < 3:
                    pos[axis + 1] = (pos[axis + 1] + 1) % size
                else:
                    pos[axis] = (pos[axis] + 2) % size
                selected = (tuple(pos), axis, 1)
                assert all(selected not in forest for _, forest in paths.values())
                hits = []
                for word, _ in paths.values():
                    edited = reduce_word(word)
                    assert (selected[0], selected[1], -1) not in edited
                    if selected in edited:
                        assert edited.count(selected) == 1
                        hits.append(edited)
                assert len(hits) == (1 if axis < 3 else 3)
                assert all(h == hits[0] for h in hits)
                assert Fraction(len(hits), 81) in (Fraction(1, 81), Fraction(1, 27))
                cases += 1
    print(f"Exact affine one-link occurrence verified in {cases} wrap and interior cases.")


def quaternion_product(a, b):
    # Four integer coordinates of a signed basis unit quaternion.
    x, y, z = a[1:]
    u, v, w = b[1:]
    return (a[0] * b[0] - x * u - y * v - z * w,
            a[0] * u + b[0] * x + y * w - z * v,
            a[0] * v + b[0] * y + z * u - x * w,
            a[0] * w + b[0] * z + x * v - y * u)


def evaluate(word, labels):
    q = (1, 0, 0, 0)
    for x, axis, sign in word:
        value = labels[x, axis]
        if sign < 0:
            value = value[0], -value[1], -value[2], -value[3]
        q = quaternion_product(q, value)
    return q


def check_affine_average():
    rng = np.random.default_rng(1414)
    size = 6
    root = (3, 0, 3, 0)
    units = tuple(tuple(s if i == j else 0 for i in range(4))
                  for j in range(4) for s in (-1, 1))
    for axis in range(4):
        words = [path(root, axis, r, size)[0] for r in product(range(3), repeat=4)]
        labels = {(x, j): units[rng.integers(8)] for w in words for x, j, _ in w}
        pos = list(root)
        if axis < 3:
            pos[axis + 1] = (pos[axis + 1] + 1) % size
        else:
            pos[axis] = (pos[axis] + 2) % size
        chosen = (tuple(pos), axis)
        original = np.sum([evaluate(w, labels) for w in words], axis=0)
        old = labels[chosen]
        new = units[(units.index(old) + 3) % 8]
        labels[chosen] = new
        changed = np.sum([evaluate(w, labels) for w in words], axis=0)
        expected_multiplicity = 1 if axis < 3 else 3
        assert int(np.sum((changed - original)**2)) == (
            expected_multiplicity**2 * sum((a - b)**2 for a, b in zip(new, old))
        )
    print("Four actual noncommuting quaternion averages verified to be affine.")


def attenuation_and_derivative(t):
    r = ive(2, t) / ive(1, t)
    r_prime = 1 - 3 * r / t - r**2
    return ive(3, t) / ive(1, t), 4 * (r / t**2 - r_prime / t)


def check_derivative():
    for t in (0.25, 2.0, 5.0, 20.0, 40.0):
        def moment(power):
            return quad(lambda x: x**power * np.exp(t * (x - 1)) * np.sqrt(1 - x*x),
                        -1, 1, epsabs=2e-14, epsrel=1e-12)[0]

        normalizer = moment(0)
        mean_1, mean_2, mean_3 = (moment(i) / normalizer for i in (1, 2, 3))
        adj, derivative = attenuation_and_derivative(t)
        assert abs(adj - (4 * mean_2 - 1) / 3) < 2e-12
        assert abs(derivative - 4 * (mean_3 - mean_2 * mean_1) / 3) < 2e-12
    for kappa in (0.8, 1.3):
        g = 0.005
        t = 4 * kappa / g**2
        adj, derivative = attenuation_and_derivative(t)
        scaled = 4 * derivative / g**4
        assert abs(scaled - 1 / kappa**2) < 1e-3
        print(f"κ={kappa}: (1−a)/g²={(1-adj)/g**2:.9g}, ∂κa/g²={scaled:.9g}")


if __name__ == "__main__":
    check_words()
    check_affine_average()
    check_derivative()
