#!/usr/bin/env python3
"""Exact SU(2) orbit algebra, not a physical Haar integration."""
from fractions import Fraction as Q
from itertools import product

ZERO = (Q(0),) * 4
ONE = (Q(1), Q(0), Q(0), Q(0))
COLORS = tuple(tuple(Q(int(j == i + 1)) for j in range(4)) for i in range(3))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def mul(a, b):
    # q=a0 I - i sum_j aj sigma_j: Hamilton quaternion multiplication.
    x, y, z, w = a
    p, q, r, s = b
    return (x*p-y*q-z*r-w*s, x*q+y*p+z*s-w*r,
            x*r-y*s+z*p+w*q, x*s+y*r-z*q+w*p)


def inv(a):
    assert sum(x*x for x in a) == 1
    return (a[0], -a[1], -a[2], -a[3])


def pmul(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if not i & j:
                out[i | j] = add(out.get(i | j, ZERO), mul(x, y))
    return out


def gauge(site, x, z, a, b):
    first = {0: ONE, **({1: a} if site == x else {})}
    second = {0: ONE, **({2: b} if site == z else {})}
    return pmul(second, first)


def gauge_inverse(site, x, z, a, b):
    first = {0: ONE, **({1: neg(a)} if site == x else {})}
    second = {0: ONE, **({2: neg(b)} if site == z else {})}
    return pmul(first, second)


def orbit(tail, head, x, z, a, b, v, prediction):
    p = pmul(gauge(tail, x, z, a, b), {0: v})
    p = pmul(p, gauge_inverse(head, x, z, a, b))
    return pmul(p, {0: inv(prediction)})


def main():
    samples = [ONE, (Q(3, 5), Q(4, 5), Q(0), Q(0)),
               (Q(1, 3), Q(2, 3), Q(2, 3), Q(0)),
               (Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2))]
    cases = 0
    order_witness = None
    for tail, head in [(0, 1), (0, 0), (1, 0)]:
        for x, z, a, b, v, prediction in product(
                range(3), range(3), COLORS, COLORS, samples, samples):
            p = orbit(tail, head, x, z, a, b, v, prediction)
            # c=1; one half of the defining trace is the scalar component.
            qinv = inv(prediction)
            first = Q(0)
            if tail == x:
                first += mul(mul(a, v), qinv)[0]
            if head == x:
                ad = mul(mul(v, a), inv(v))
                first -= mul(mul(ad, v), qinv)[0]
            assert p.get(1, ZERO)[0] == first
            n_x = int(x == tail) + int(x == head)
            n_z = int(z == tail) + int(z == head)
            contact = p.get(3, ZERO)[0]
            assert abs(contact) <= n_x * n_z
            if not n_x or not n_z:
                assert contact == 0
            if tail != head and x == tail and z == head:
                expected = -mul(mul(mul(a, v), b), qinv)[0]
                assert contact == expected
            if x == z == tail and head != tail:
                correct = mul(mul(mul(b, a), v), qinv)[0]
                wrong = mul(mul(mul(a, b), v), qinv)[0]
                assert contact == correct
                if correct != wrong:
                    order_witness = (correct, wrong)
            cases += 1
    assert order_witness is not None
    print('PASS: exact ordered SU(2) gauge-orbit contact cases =', cases)
    print('NEGATIVE: commuting generator order changes contact from',
          order_witness[0], 'to', order_witness[1])

    for side in (1, 2, 3):
        sites = list(product(range(side), repeat=4))
        edges = []
        for x in sites:
            for mu in range(4):
                y = list(x)
                y[mu] = (y[mu] + 1) % side
                edges.append((x, tuple(y)))
        weights = {x: Q(1 + sum(x)) for x in sites}
        lhs = Q(0)
        for tail, head in edges:
            touched = set((tail, head))
            lhs += sum(weights[x]*weights[z]*
                       (int(x == tail)+int(x == head))*
                       (int(z == tail)+int(z == head))
                       for x, z in product(touched, repeat=2))
        rhs = sum((weights[t]+weights[h])**2 for t, h in edges)
        assert lhs == rhs
        unweighted = sum(sum((int(x == t)+int(x == h))*
                             (int(z == t)+int(z == h))
                             for x, z in product(set((t, h)), repeat=2))
                         for t, h in edges)
        assert unweighted == 4*len(edges)
        print('PASS: periodic 4D incidence side =', side,
              'bonds =', len(edges), 'unweighted contact count =', unweighted)
    cycle_flow = [Q(1)]*4
    assert all(cycle_flow[x]-cycle_flow[(x-1) % 4] == 0 for x in range(4))
    assert sum(abs(x) for x in cycle_flow) == 4
    print('NEGATIVE: nonzero cycle flow has zero divergence; no inverse l1 bound')
    print('PASS: finite local algebra only; physical Ward identity uses analytic covariance')


if __name__ == '__main__':
    main()
