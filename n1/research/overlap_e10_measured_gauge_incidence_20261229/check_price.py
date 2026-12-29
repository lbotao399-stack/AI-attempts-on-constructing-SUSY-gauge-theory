"""Mixed signed transposes, masked factors and the common-scale estimate."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def check(test, where):
    if not test:
        raise AssertionError(where)


def subsets(items):
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def step(z, i, d):
    a = list(z)
    a[i] = (a[i] + d) % 5
    return tuple(a)


def delta(f, i):
    return {z: f[step(z, i, 1)] - f[step(z, i, -1)] for z in f}


def mixed(f, marks):
    for i in marks:
        f = delta(f, i)
    return f


def inner(v, w):
    return sum(v[k] * w[k] for k in v)


def transposes():
    # Counting Haar on a product of cycles. Use the whole nonconstant
    # density, including its zeros. No pointwise force quotient.
    count = sensitive = 0
    for n in range(1, 5):
        all_idx = tuple(range(n))
        zset = list(product(range(5), repeat=n))
        for a in range(5):
            F = {z: prod(1 + v*v for v in z) + 7*sum(z) + a*(1 + z[-1]) for z in zset}
            w = {z: (z[0] + z[-1] + a) % 5 for z in zset}
            J = {z: F[z] * w[z] for z in zset}
            B = {z: int((sum(v*v for v in z) + a) % 4 == 2) - prod(z) for z in zset}
            vals = {}
            for S in subsets(all_idx):
                rest = tuple(i for i in all_idx if i not in S)
                d = mixed(J, rest)
                t = (-1)**len(S) * inner(mixed(d, S[::-1]), B)
                check(t == inner(d, mixed(B, S)), "transpose order or sign")
                check(mixed(J, S) == mixed(J, S[::-1]), "directions must commute")
                vals[S] = t
                if S:
                    bad = (-1)**len(S) * inner(mixed(F, rest + S), {z: B[z]*w[z] for z in zset})
                    sensitive += t != bad
                for i in S:
                    b0 = {z: B[z[:i] + (1,) + z[i+1:]] for z in zset}
                    check(inner(mixed(d, S), b0) == 0, "deleted coordinate")
                count += len(zset)
            check(sum(vals.values()) == 0, "positive completion")
            for i in all_idx:
                for S, v in vals.items():
                    if i not in S:
                        check(v + vals[tuple(sorted((*S, i)))] == 0, "partner")
    check(sensitive, "insensitive to omission of density derivative")
    return count, sensitive


def masks():
    points = 0
    m, x = Q(-2, 7), Q(11, 5)
    for n in range(6):
        idx = tuple(range(n))
        for cuts in product((Q(0), Q(1, 5), Q(2, 3), Q(1)), repeat=n):
            expansion = sum((-1)**len(sub) * prod(cuts[i] for i in sub)
                            for sub in subsets(idx))
            g = prod(1 - b for b in cuts)
            check(g == expansion, "inclusion and exclusion")
            result = x
            for c in reversed(cuts):
                result = m + (1 - c) * (result - m)
            check(result == m + g*(x-m), "centered mask")
            check(result-x == -(1-g)*(x-m), "incidence")
            if 1 in cuts:
                check(result == m, "plateau")
            points += 1
    return points


def levels():
    count = 0
    ratios = (3, 9, 3, 27, 3, 9)
    mesh = [11]
    for m in ratios:
        mesh.append(mesh[-1] * m)
    for p in range(1, 5):
        for ends in product(range(len(mesh)), repeat=p):
            omitted = set(ends)
            for A in (0, 1, 5, 13):
                fine = prod(mesh[s]**A for s in ends)
                price = mesh[0]**(p*A)
                lost = 1
                failed = 1
                descendants = 1
                for l, ratio in enumerate(ratios):
                    active = sum(s > l for s in ends)
                    price *= ratio**(A*active)
                    descendants *= ratio**(4*active)
                    if active:
                        if l in omitted:
                            lost *= ratio**((A+4)*p)
                        else:
                            failed *= ratio**((A+4)*p)
                check(fine == price, "active scales")
                check(fine * descendants <= mesh[0]**(A*p)*lost*failed, "missing failure charge")
                check(lost <= max(ratios)**((A+4)*p*p), "omitted scales")
                count += 1
    return count


def geometry():
    # Lower digits live in their original u-cell. Any occupied u-edge
    # that shares bonds with a lower path is in its immediate star.
    u, n = 9, 27
    count = 0
    for site in product(range(n), repeat=3):
        z = [0, 0, 0]
        o = tuple((t//u)*u for t in site)
        for length in (9, 3, 1):
            if length == 3:
                check(tuple(z) == o, "wrong ternary prefix")
            for axis in range(3):
                for _ in range((site[axis]//length) % 3):
                    if length < u:
                        check(all(b <= x < b+u for b, x in zip(o, z)), "left lower cell")
                        if all(x % u == 0 for j, x in enumerate(z) if j != axis):
                            check(tuple((x//u)*u for x in z) == o, "nonincident protected edge")
                    z[axis] += length
        check(tuple(z) == site, "endpoint")
        count += 1
    return count


if __name__ == "__main__":
    print("PASS transposes and density failures", *transposes(),
          "masks", masks(), "scale lists", levels(), "ternary sites", geometry())
