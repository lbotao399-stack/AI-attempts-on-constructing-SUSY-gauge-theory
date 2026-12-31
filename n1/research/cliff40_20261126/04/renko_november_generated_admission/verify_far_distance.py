"""Exact finite controls for far_distance_mass_tail.md (Python standard library).
These tests check finite algebra/combinatorics; they do not evaluate a gauge integral.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb


def shell_cap():
    checks = 0
    for i in range(8, 1001):
        assert comb(i, 5) * 1920 >= i**5
        checks += 1
    for h, threshold, s, theta in product(
            (1, 2, 1296), (Q(1), Q(1, 4)), (1, 3, 100),
            (Q(1, 2), Q(1, 7), Q(2))):
        price = Q(1920 * h * (4*s+1)**4, 1) / (threshold * theta**5)
        i = 8 + (price.numerator + price.denominator - 1)//price.denominator
        assert i >= 8 and i > price
        assert threshold * theta**5 * comb(i, 5) > h * (4*s*i+1)**4
        checks += 1
    print("shell_cap", checks)


def torus(dim, side):
    cells = list(product(range(side), repeat=dim))
    def dist(x, y):
        return sum(min(abs(a-b), side-abs(a-b)) for a, b in zip(x, y))
    return cells, dist


def mass_kernel():
    fixtures = rows = columns = quadratics = asymmetric = 0
    cases = [(1, s) for s in range(3, 9)] + [(2, 3), (2, 4), (3, 3), (4, 3)]
    for dim, side in cases:
        cells, dist = torus(dim, side)
        d = [dist(x, cells[0]) for x in cells]
        for rho in (Q(1, 2), Q(3, 4)):
            w = [rho**a for a in d]
            kernel = [[rho**(d[i]+dist(x, y)+d[j])
                       + (rho**(2*d[i]) if dist(x, y) <= 2 else 0)
                       for j, y in enumerate(cells)] for i, x in enumerate(cells)]
            h = ((1+rho)/(1-rho))**dim + rho**(-4)*5**dim
            for i in range(len(cells)):
                assert sum(kernel[i]) <= h*w[i]
                assert sum(kernel[j][i] for j in range(len(cells))) <= h*w[i]
                rows += 1
                columns += 1
            asymmetric += sum(kernel[i][j] != kernel[j][i]
                              for i in range(len(cells)) for j in range(i))
            for offset in range(3):
                v = [Q((i+offset)%5-2, 1+i%3) for i in range(len(cells))]
                raw = sum(kernel[i][j]*abs(v[i]*v[j])
                          for i in range(len(cells)) for j in range(len(cells)))
                rc = sum(v[i]**2 * (sum(kernel[i]) + sum(kernel[j][i]
                         for j in range(len(cells)))) for i in range(len(cells)))/2
                assert raw <= rc <= h*sum(a*b*b for a, b in zip(w, v))
                quadratics += 1
            fixtures += 1
    assert asymmetric > 0
    print("mass_kernel", fixtures, rows, columns, quadratics, asymmetric)


def cluster_controls():
    configs = joint = connections = tails = dilated = products = 0
    for dim, side in [(1, 5), (1, 7), (2, 3)]:
        cells, dist = torus(dim, side)
        n = len(cells)
        nbr = [[j for j in range(n) if dist(cells[i], cells[j]) == 1] for i in range(n)]
        degree = max(map(len, nbr))
        p = Q(1, 16*degree)
        weights = []
        expanded = [Q(0)]*(1 << n)
        conn = [[Q(0)]*n for _ in range(n)]
        for mask in range(1 << n):
            k = mask.bit_count()
            prob = Q(1, 2)*p**k*(1-p)**(n-k) + (Q(1, 2) if mask == 0 else 0)
            weights.append(prob)
            dilate = mask
            for i in range(n):
                if mask >> i & 1:
                    for j in nbr[i]:
                        dilate |= 1 << j
            expanded[dilate] += prob
            for x in range(n):
                if not (mask >> x & 1):
                    continue
                seen = {x}
                todo = [x]
                while todo:
                    i = todo.pop()
                    for j in nbr[i]:
                        if mask >> j & 1 and j not in seen:
                            seen.add(j)
                            todo.append(j)
                for z in seen:
                    conn[x][z] += prob
            configs += 1
        assert sum(weights) == 1
        # Superset zeta sums give every joint event with exact rational weights.
        raw_joint = weights[:]
        dil_joint = expanded[:]
        for bit in range(n):
            for mask in range(1 << n):
                if not (mask >> bit & 1):
                    raw_joint[mask] += raw_joint[mask | (1 << bit)]
                    dil_joint[mask] += dil_joint[mask | (1 << bit)]
        volume = degree + 1
        for mask in range(1 << n):
            k = mask.bit_count()
            assert raw_joint[mask] <= p**k
            assert dil_joint[mask] <= volume**k * p**((k+volume-1)//volume)
            joint += 1
            dilated += 1
        for x in range(n):
            for z in range(n):
                d = dist(cells[x], cells[z])
                assert conn[x][z] <= p*(degree*p)**d
                connections += 1
            ratio = 2*degree*p
            for threshold in range(max(dist(cells[x], z) for z in cells)+1):
                actual = sum(2**dist(cells[x], cells[z])*conn[x][z]
                             for z in range(n) if dist(cells[x], cells[z]) > threshold)
                assert actual <= p*ratio**(threshold+1)/(1-ratio)
                tails += 1
        # Every distinct subset obeys the nonnegative path-product majorant.
        clean, bad = Q(1, 7), Q(3, 2)
        for mask in range(1 << n):
            value = Q(0)
            sub = mask
            while True:
                value += clean**(mask.bit_count()-sub.bit_count()) * (
                    bad-clean)**sub.bit_count() * raw_joint[sub]
                if sub == 0:
                    break
                sub = (sub-1) & mask
            assert value <= (clean+(bad-clean)*p)**mask.bit_count()
            products += 1
        # Despite all-order alarms and short clusters, latent-mixture covariance persists.
        x, z = 0, n-1
        cov = raw_joint[(1 << x) | (1 << z)] - raw_joint[1 << x]*raw_joint[1 << z]
        assert cov == p*p/4
    print("clusters", configs, joint, connections, tails, dilated, products)


def denominator_algebra():
    checks = 0
    for k in range(1, 38):
        w = [2, 3+k, 5, 1+2*k]
        a = [3, k-4, -5, 2*k-1]
        da = [k, 8, 1-k, -2]
        score = [-3, 3*k-1, 2, 9-k]
        z = sum(w)
        numerator = sum(x*y for x, y in zip(w, a))
        dn = sum(wi*(di-ai*hi) for wi, di, ai, hi in zip(w, da, a, score))
        dz = -sum(wi*hi for wi, hi in zip(w, score))
        eda = Q(sum(wi*di for wi, di in zip(w, da)), z)
        eah = Q(sum(wi*ai*hi for wi, ai, hi in zip(w, a, score)), z)
        eh = -Q(dz, z)
        assert Q(dn*z-numerator*dz, z*z) == eda-(eah-Q(numerator,z)*eh)
        checks += 1
    print("normalized_score", checks)


if __name__ == "__main__":
    shell_cap()
    mass_kernel()
    cluster_controls()
    denominator_algebra()

