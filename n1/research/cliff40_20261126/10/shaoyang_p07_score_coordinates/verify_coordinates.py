#!/usr/bin/env python3
"""Exact finite controls for source-weighted score coordinates.

No original Wilson/SU(2) gauge integration and no physical mixing claim.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def partitions(xs):
    if not xs:
        yield []
        return
    x, *tail = xs
    for pi in partitions(tail):
        yield [(x,)] + pi
        for i in range(len(pi)):
            yield pi[:i] + [(x,) + pi[i]] + pi[i + 1:]


PARTITIONS = {r: tuple(partitions(tuple(range(r)))) for r in range(1, 5)}


class Law:
    def __init__(self, weights, functions):
        self.Z = sum(weights, Q(0))
        assert self.Z > 0 and all(w >= 0 for w in weights)
        self.p = tuple(w / self.Z for w in weights)
        self.functions = tuple(tuple(map(Q, f)) for f in functions)
        self.cache = {(): Q(1)}
        assert all(len(f) == len(self.p) for f in self.functions)

    def moment(self, labels):
        key = tuple(sorted(labels))
        if key not in self.cache:
            self.cache[key] = sum((
                p * prod(self.functions[j][x] for j in key)
                for x, p in enumerate(self.p)), Q(0))
        return self.cache[key]

    def cumulant(self, labels):
        return sum((
            Q((-1) ** (len(pi) - 1) * factorial(len(pi) - 1)) *
            prod(self.moment(tuple(labels[j] for j in block)) for block in pi)
            for pi in PARTITIONS[len(labels)]), Q(0))

    def tilt(self, label):
        g = self.functions[label]
        assert all(x >= 0 for x in g)
        a = self.moment((label,))
        assert a > 0
        return a, Law([p * x for p, x in zip(self.p, g)], self.functions)


def coordinates(law, g, scores):
    a, tilted = law.tilt(g)
    delta = {b: tilted.moment((b,)) - law.moment((b,)) for b in scores}
    dc = {(b, c): tilted.cumulant((b, c)) - law.cumulant((b, c))
          for b, c in product(scores, repeat=2)}
    dk = {(b, c, d): tilted.cumulant((b, c, d)) - law.cumulant((b, c, d))
          for b, c, d in product(scores, repeat=3)}
    for b in scores:
        assert law.cumulant((g, b)) == a * delta[b]
    for b, c in product(scores, repeat=2):
        assert law.cumulant((g, b, c)) == a * (dc[b, c] + delta[b] * delta[c])
    for b, c, d in product(scores, repeat=3):
        rhs = a * (dk[b, c, d] + delta[b] * dc[c, d]
                   + delta[c] * dc[b, d] + delta[d] * dc[b, c]
                   + delta[b] * delta[c] * delta[d])
        assert law.cumulant((g, b, c, d)) == rhs
    return a, delta, dc, dk


def check_weighted(law, g, scores, weights):
    a, delta, dc, dk = coordinates(law, g, scores)
    a1 = sum((weights[b] * abs(delta[b]) for b in scores), Q(0))
    a2 = sum((weights[b] * weights[c] * abs(dc[b, c])
              for b, c in product(scores, repeat=2)), Q(0))
    a3 = sum((weights[b] * weights[c] * weights[d] * abs(dk[b, c, d])
              for b, c, d in product(scores, repeat=3)), Q(0))
    s2 = sum((weights[b] * weights[c] * abs(law.cumulant((g, b, c)))
              for b, c in product(scores, repeat=2)), Q(0))
    s3 = sum((weights[b] * weights[c] * weights[d] *
              abs(law.cumulant((g, b, c, d)))
              for b, c, d in product(scores, repeat=3)), Q(0))
    assert s2 <= a * (a2 + a1 ** 2)
    assert s3 <= a * (a3 + 3 * a1 * a2 + a1 ** 3)
    assert abs(s2 / a - a2) <= a1 ** 2
    assert abs(s3 / a - a3) <= 3 * a1 * a2 + a1 ** 3
    c = max(abs(x) for b in scores for x in law.functions[b])
    w = sum(weights.values())
    assert a1 <= 2 * c * w
    assert a2 <= 2 * c ** 2 * w ** 2
    assert a3 <= 4 * c ** 3 * w ** 3
    assert s2 <= 6 * a * c ** 2 * w ** 2
    assert s3 <= 24 * a * c ** 3 * w ** 3
    # The separate pointwise polynomial certificate proves these sharper bounds.
    assert s2 <= 4 * a * c ** 2 * w ** 2
    assert s3 <= 8 * a * c ** 3 * w ** 3
    return a, a1, a2, a3, s2, s3


def polynomial_controls():
    vertices = tuple(product((0, 1), repeat=3))

    def h4_integer(rows):
        # This is exactly 12*h4, with no floating-point arithmetic.
        first = 3 * sum(x * y * z for x, y, z in rows)
        second = -2 * sum(
            rows[i][k] * rows[j][(k + 1) % 3] * rows[j][(k + 2) % 3]
            for i in range(4) for j in range(4) if i != j for k in range(3))
        third = 3 * sum(rows[i][0] * rows[j][1] * rows[k][2]
                        for i, j, k in permutations(range(4), 3))
        return first + second + third

    values = [h4_integer(rows) for rows in product(vertices, repeat=4)]
    assert len(values) == 4096 and min(values) == -9 and max(values) == 12
    assert all(-12 <= value <= 12 for value in values)
    symmetric = [h4_integer(rows) for rows in
                 combinations_with_replacement(vertices, 4)]
    assert len(symmetric) == 330 and min(symmetric) == -9 and max(symmetric) == 12
    print('PASS: multiaffine 12*h4 certificate; 4096 ordered vertices,',
          '330 row multisets; exact range = [-9,12]')

    # Independent three-copy identity: averaging it over the four triples of
    # four rows gives h4. This also records why three copies alone were too weak.
    def h3(rows):
        first = Q(sum(x * y * z for x, y, z in rows), 3)
        second = -Q(1, 3) * sum(
            rows[i][k] * rows[j][(k + 1) % 3] * rows[j][(k + 2) % 3]
            for i in range(3) for j in range(3) if i != j for k in range(3))
        third = sum(rows[i][0] * rows[j][1] * rows[k][2]
                    for i, j, k in permutations(range(3)))
        return first + second + third

    three = [h3(rows) for rows in product(vertices, repeat=3)]
    assert min(three) == -Q(4, 3) and max(three) == Q(4, 3)
    for rows in combinations_with_replacement(vertices, 4):
        elevated = sum((h3(tuple(rows[j] for j in ids))
                        for ids in combinations(range(4), 3)), Q(0)) / 4
        assert elevated == Q(h4_integer(rows), 12)
    print('NEGATIVE first certificate: three-copy range = [-4/3,4/3];',
          'four-copy refinement verified exactly')

    # A nonuniform law verifies E h4=P independently of the range certificate.
    probabilities = [Q(i + 1, 36) for i in range(8)]
    moments = {}
    for mask in range(8):
        moments[mask] = sum((p * prod(v[j] for j in range(3) if mask >> j & 1)
                             for p, v in zip(probabilities, vertices)), Q(0))
    pp = moments[7] - 2 * (moments[1] * moments[6] +
                          moments[2] * moments[5] + moments[4] * moments[3])
    pp += 6 * moments[1] * moments[2] * moments[4]
    average = sum((prod(probabilities[i] for i in ids) *
                   Q(h4_integer(tuple(vertices[i] for i in ids)), 12)
                   for ids in product(range(8), repeat=4)), Q(0))
    assert average == pp
    print('PASS: four-copy expectation identity under nonuniform rational law')

    for n in range(1, 11):
        q = Q(1, 2 ** n)
        law = Law([1 - q, q], [[0, 1], [-1, 1]])
        r1 = abs(law.cumulant((0, 1))) / q
        r2 = abs(law.cumulant((0, 1, 1))) / q
        r3 = abs(law.cumulant((0, 1, 1, 1))) / q
        assert r1 == 2 * (1 - q)
        assert r2 == 4 * abs((1 - q) * (1 - 2 * q))
        assert r3 == 8 * abs((1 - q) * (1 - 6 * q * (1 - q)))
        assert r1 <= 2 and r2 <= 4 and r3 <= 8
    print('PASS: sharpness sequence q=2^(-n), n=1..10;',
          'last ratios =', r1, r2, r3)


def generic_controls():
    raw_weights = list(map(Q, [2, 3, 5, 7]))
    score_functions = [
        [Q(-1), Q(1), Q(1, 2), Q(-1, 3)],
        [Q(1, 4), Q(-1), Q(2, 3), Q(1)],
        [Q(-1, 2), Q(1, 3), Q(1), Q(-1)],
    ]
    real = list(map(Q, [2, -3, 7, -1]))
    imag = list(map(Q, [1, 4, -2, 3]))
    checks = 0
    for event in product([0, 1], repeat=4):
        gre = [e * x for e, x in zip(event, real)]
        gim = [e * x for e, x in zip(event, imag)]
        positive_parts = [
            [max(x, Q(0)) for x in gre],
            [max(-x, Q(0)) for x in gre],
            [max(x, Q(0)) for x in gim],
            [max(-x, Q(0)) for x in gim],
        ]
        functions = score_functions + [gre, gim] + positive_parts
        law = Law(raw_weights, functions)
        scores = tuple(range(3))
        w = {b: Q((b + 1) ** 2) for b in scores}
        for label in range(5, 9):
            if law.moment((label,)):
                check_weighted(law, label, scores, w)
                check_weighted(law, label, scores, {b: Q(1) for b in scores})
                checks += 1
        for r in (1, 2, 3):
            for labels in product(scores, repeat=r):
                assert law.cumulant((3,) + labels) == (
                    law.cumulant((5,) + labels) - law.cumulant((6,) + labels))
                assert law.cumulant((4,) + labels) == (
                    law.cumulant((7,) + labels) - law.cumulant((8,) + labels))
                # Direct polynomial identity and bound for signed real and
                # imaginary source coefficients, without Jordan factors.
                means = {b: law.moment((b,)) for b in scores}
                bvalues = []
                for state in range(len(law.p)):
                    centered = [law.functions[b][state] - means[b] for b in labels]
                    if r == 1:
                        bvalue = centered[0]
                    elif r == 2:
                        bvalue = prod(centered) - law.cumulant(labels)
                    else:
                        bvalue = prod(centered) - law.cumulant(labels)
                        for k in range(3):
                            pair = tuple(labels[j] for j in range(3) if j != k)
                            bvalue -= centered[k] * law.cumulant(pair)
                    assert abs(bvalue) <= 2 ** r
                    bvalues.append(bvalue)
                for source in (3, 4):
                    from_polynomial = sum((p * law.functions[source][state] * bvalues[state]
                                           for state, p in enumerate(law.p)), Q(0))
                    assert law.cumulant((source,) + labels) == from_polynomial
                    source_mass = sum((p * abs(law.functions[source][state])
                                       for state, p in enumerate(law.p)), Q(0))
                    assert abs(from_polynomial) <= 2 ** r * source_mass
        # The physical measure's overall scale cancels in Z_G/Z and every tilt.
        scaled = Law([Q(13, 7) * x for x in raw_weights], functions)
        for label in range(5, 9):
            a = law.moment((label,))
            assert a == scaled.moment((label,))
            if a:
                aa, t = law.tilt(label)
                bb, u = scaled.tilt(label)
                assert aa == bb and t.p == u.p
        # An unnormalized constant covariance fails the same scale check.
        assert law.Z - law.Z ** 2 != scaled.Z - scaled.Z ** 2
    print('PASS: positive-tilt/Jordan/weighted/repeated-index cases =', checks)
    print('PASS: unnormalized measure scale cancels; raw constant covariance fails')


def rare_sector_controls():
    eps = Q(1, 3)
    for n in (2, 4, 6, 8):
        states, weights = [], []
        q = Q(1, n)
        for r in (0, 1):
            for spins in product((-1, 1), repeat=n):
                iid = Q(1, 2 ** n)
                if r:
                    special = Q(1, 2) if abs(sum(spins)) == n else Q(0)
                else:
                    special = Q(1, comb(n, n // 2)) if sum(spins) == 0 else Q(0)
                conditional = eps * iid + (1 - eps) * special
                p = (q if r else 1 - q) * conditional
                assert p > 0
                states.append((r, spins))
                weights.append(p)
        scores = tuple(range(n))
        functions = [[spins[i] for _, spins in states] for i in scores]
        functions.append([r for r, _ in states])
        g = n
        law = Law(weights, functions)
        assert law.Z == 1 and law.moment((g,)) == q
        a, tilted = law.tilt(g)
        s2 = Q(0)
        weighted_s2 = Q(0)
        w = {i: Q((i + 1) ** 2) for i in scores}
        for i in scores:
            assert law.moment((i,)) == 0
            assert tilted.moment((i,)) == 0
            assert law.cumulant((g, i)) == 0
            for j in scores:
                assert law.cumulant((i, j)) == int(i == j)
                value = law.cumulant((g, i, j))
                target = (1 - eps) / n if i != j else Q(0)
                assert value == target
                assert value == a * (tilted.cumulant((i, j)) -
                                     law.cumulant((i, j)))
                s2 += abs(value)
                weighted_s2 += w[i] * w[j] * abs(value)
        assert s2 == (1 - eps) * (n - 1)
        expected = (1 - eps) / n * (sum(w.values()) ** 2 -
                                    sum(x * x for x in w.values()))
        assert weighted_s2 == expected
        print('NEGATIVE rare-sector N =', n, 'q =', q,
              'covariance row sum = 1; first response = 0;',
              'double-score sum =', s2, '; weighted =', weighted_s2)


def triple_parity_controls():
    theta = Q(1, 3)
    for m in (1, 2):
        n = 3 * m
        states, weights = [], []
        for r in (-1, 1):
            for spins in product((-1, 1), repeat=n):
                p = Q(1, 2)
                for j in range(m):
                    p *= Q(1, 8) * (1 + theta * r *
                                     prod(spins[3 * j:3 * j + 3]))
                assert p > 0
                states.append((r, spins))
                weights.append(p)
        scores = tuple(range(n))
        functions = [[spins[i] for _, spins in states] for i in scores]
        functions.append([int(r == 1) for r, _ in states])
        g = n
        law = Law(weights, functions)
        assert law.Z == 1
        for i in scores:
            assert law.cumulant((g, i)) == 0
            for j in scores:
                assert law.cumulant((i, j)) == int(i == j)
                assert law.cumulant((g, i, j)) == 0
        total = Q(0)
        for i, j, k in product(scores, repeat=3):
            same_group = i // 3 == j // 3 == k // 3
            expected = theta / 2 if same_group and len({i, j, k}) == 3 else Q(0)
            value = law.cumulant((g, i, j, k))
            assert value == expected
            total += abs(value)
        assert total == 3 * m * theta
        print('NEGATIVE triple parity m =', m,
              'all first/two-score responses = 0; triple-score sum =', total)


def main():
    polynomial_controls()
    generic_controls()
    rare_sector_controls()
    triple_parity_controls()
    print('PASS: exact finite algebra only; no original-measure mixing theorem')


if __name__ == '__main__':
    main()
