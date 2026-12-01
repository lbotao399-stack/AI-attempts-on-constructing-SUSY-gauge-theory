"""Verify the projected mixtures and physical replica normalizations over rationals."""

from fractions import Fraction as F
from itertools import product


def wedge(left, right):
    return left[0]*right[1] - left[1]*right[0]


def kernels(first, second):
    c, s, tau = first
    d, v, mixing = second
    return (-F(wedge(s, mixing)+wedge(v, tau), 2),
            F(wedge(c, mixing)+wedge(d, tau), 2))


def check():
    fields = [((1, -1), (3, 4), (5, 2)), ((2, 5), (-1, 7), (-2, 1)),
              ((4, -2), (8, 3), (1, -4)), ((3, 1), (-5, -2), (2, 6))]
    wilson = [F(1, 3), F(1, 7), F(3, 8), F(2, 5)]
    pf = [F(1, 5), F(3, 4), F(5, 2), F(9, 8)]
    z = sum(w*p for w, p in zip(wilson, pf))
    physical = [w*p/z for w, p in zip(wilson, pf)]
    pairs = []
    for i, j in product(range(4), repeat=2):
        raw = kernels(fields[i], fields[j])
        normalized = tuple(x/(pf[i]*pf[j]) for x in raw)
        pairs.append((physical[i]*physical[j], wilson[i]*wilson[j]/z**2,
                      raw, normalized))
    mean = [sum(p*y[k] for p, _, _, y in pairs) for k in range(2)]
    cov = [[sum(p*(y[k]-mean[k])*(y[l]-mean[l]) for p, _, _, y in pairs)
            for l in range(2)] for k in range(2)]
    assert cov[0][0]*cov[1][1] > cov[0][1]**2
    checks = 0
    for a, b in product(range(-3, 4), repeat=2):
        if a == b == 0:
            continue
        for c, s, tau in fields:
            for field in fields:
                current = kernels(((0, 0), s, (0, 0)), field)
                mass = kernels((c, (0, 0), (0, 0)), field)
                assert a*current[0]+b*current[1] == a*current[0]
                assert a*mass[0]+b*mass[1] == b*mass[1]
        values = [(p, a*y[0]+b*y[1]) for p, _, _, y in pairs]
        for sign in (-1, 1):
            normalized_part = sum(p*max(sign*w, 0) for p, w in values)
            raw_part = sum(w*max(sign*(a*r[0]+b*r[1]), 0) for _, w, r, _ in pairs)
            assert normalized_part == raw_part
        avg = sum(p*w for p, w in values)
        var = sum(p*(w-avg)**2 for p, w in values)
        assert var == a*a*cov[0][0]+2*a*b*cov[0][1]+b*b*cov[1][1]
        parts = [sum(p*max(sign*w, 0) for p, w in values) for sign in (-1, 1)]
        assert var >= 4*parts[0]*parts[1]
        checks += 1
    return checks


if __name__ == '__main__':
    print('Exact mixed-filter, physical sign-part, and covariance directions:', check())
