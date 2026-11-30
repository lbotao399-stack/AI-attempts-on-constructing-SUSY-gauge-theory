"""Exact conditional Wilson center averages on independent parallel sheets."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from check_center_time_separator import TIMES, SPATIAL, SITES, base_faces, plaquette_price


def moment(means, indices, parity=1):
    chosen = set(indices)
    return (prod(means[i] for i in chosen)
            + parity * prod(a for i, a in enumerate(means) if i not in chosen)) / (
                1 + parity * prod(means))


def covariance(means, u, v, parity=1):
    return (parity * (1 - means[u]**2) * (1 - means[v]**2)
            * prod(a for i, a in enumerate(means) if i not in (u, v))
            / (1 + parity * prod(means))**2)


def exact_moments():
    means = [F(-2, 3), F(1, 2), F(0), F(4, 7), F(-3, 5)]
    for parity in (-1, 1):
        rows = [(bits, prod(1 + a*b for a, b in zip(means, bits)))
                for bits in product((-1, 1), repeat=len(means)) if prod(bits) == parity]
        for subset in product((0, 1), repeat=len(means)):
            inds = [i for i, bit in enumerate(subset) if bit]
            expected = (sum(w*prod(bits[i] for i in inds) for bits, w in rows)
                        / sum(w for _, w in rows))
            assert expected == moment(means, inds, parity)
        for u, v in combinations(range(len(means)), 2):
            assert (moment(means, [u, v], parity) - moment(means, [u], parity)
                    * moment(means, [v], parity)) == covariance(means, u, v, parity)


def cycle_bounds():
    samples = (F(-4, 5), F(0), F(2, 3))
    count = 0
    for n in range(3, 8):
        for means in product(samples, repeat=n):
            denom = (1 + prod(means))**2
            for lag in range(1, (n+1)//2):
                total = sum((1-a*a)*(1-means[(t+lag) % n]**2)
                            * prod(abs(v) for j, v in enumerate(means)
                                   if j not in (t, (t+lag) % n))
                            for t, a in enumerate(means))
                assert 3*total <= 4*denom
                count += 1
    q = F(9999, 10000)
    triangle = [-q, q, q]
    tight = sum(abs(covariance(triangle, u, v)) for u, v in combinations(range(3), 2))
    assert F(133333, 100000) < tight < F(4,3)
    print(count, 'exact lag bounds; a frustrated triangle exceeds 133333/100000')


def wilson_layers():
    # All sixteen flat-plane flips on one layer of the existing SU(2) test.
    # Two x planes each carry one bond, y and z each carry two.
    faces = base_faces()
    labels = [(i, k) for i in SPATIAL for k in range(SITES if i == 0 else 1)]
    bond = {(x, i): labels.index((i, x if i == 0 else 0))
            for x in range(SITES) for i in SPATIAL}
    signs = list(product((-1, 1), repeat=len(labels)))
    weights, biases = [], []
    for t in range(TIMES):
        row = [1] * len(signs)
        means = []
        for j in range(len(labels)):
            pair = []
            for sign in (1, -1):
                pair.append(prod(plaquette_price(faces[t, x, i, 3], int(sign < 0))
                                 for (x, i), label in bond.items() if label == j))
            means.append(F(pair[0]-pair[1], sum(pair)))
            for s, choices in enumerate(signs):
                row[s] *= pair[int(choices[j] < 0)]
        weights.append(row)
        biases.append(means)
    # Fix the first slice's four flips by simultaneous constant shifts.
    # Compare a true joint Haar-orbit sum with the separate chain answers.
    z = 0
    totals = [0] * (TIMES*len(labels))
    pairs = [[0] * len(totals) for _ in totals]
    for others in product(signs, repeat=TIMES-1):
        states = [signs[-1], *others]
        increments = [tuple(a*b for a, b in zip(s, states[(t+1) % TIMES]))
                      for t, s in enumerate(states)]
        weight = prod(weights[t][signs.index(s)] for t, s in enumerate(increments))
        bits = [a for s in increments for a in s]
        z += weight
        for j, a in enumerate(bits):
            totals[j] += weight*a
            for k, b in enumerate(bits):
                pairs[j][k] += weight*a*b
    for j, k in product(range(len(totals)), repeat=2):
        t, chain = divmod(j, len(labels))
        u, other = divmod(k, len(labels))
        means = [v[chain] for v in biases]
        assert F(totals[j], z) == moment(means, [t])
        cov = F(pairs[j][k], z) - F(totals[j]*totals[k], z*z)
        if j == k:
            assert cov == 1-moment(means, [t])**2
        elif chain != other:
            assert cov == 0
        else:
            assert cov == covariance(means, t, u)
    print('4096 Wilson sheet configurations and all 256 second moments passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    exact_moments()
    cycle_bounds()
    wilson_layers()
