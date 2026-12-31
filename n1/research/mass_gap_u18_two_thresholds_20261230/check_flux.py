"""Rational controls for the signed current calculation. No lattice simulation."""

from fractions import Fraction as Q
from itertools import product


def require(test, where):
    if not test:
        raise ValueError(f"flux regression in {where}")


times = (1, 2, 3)
weights = (3, -3, 1)
pairs = tuple(product(range(3), repeat=2))


def read(m, w=weights):
    return sum(w[j] * w[k] * m[j, k] for j, k in pairs)


def check_price():
    # No symmetry of the nine entries, no stochastic error model.
    corners = [read(dict(zip(pairs, bits))) for bits in product((-1, 1), repeat=9)]
    require(max(corners) == -min(corners) == 49, "entrywise sharp price")
    require(corners.count(49) == corners.count(-49) == 1, "extremal signs")
    for i, j in pairs:
        p = {(s, t): times[s]**i * times[t]**j for s, t in pairs}
        require(read(p) == int(i == j == 0), "mixed monomial")
    for q in range(2, 65):
        for j in range(q+1):
            z = 1 + Q(2*j, q)
            require(abs(2*(z-2)**2 - 1) <= 1, "dual polynomial")
    m = {(j, k): -1 - x*x - y*y + 10*x*y
         for j, x in enumerate(times) for k, y in enumerate(times)}
    for j, k in pairs:
        require(m[j, j] > 0, "positive diagonal")
        if j != k:
            require(m[j, k]**2 < m[j, j]*m[k, k], "strict pair test")
    require(read(m) == -1, "joint failure missed by all pairs")
    require(read(m, (2, -1, 0)) > 0, "missing quadratic cancellation")


def check_conjugation():
    # Exact Gaussian integers via two real coordinates.
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    m = {(j, k): 0 for j, k in pairs}
    form, wrong = 0, 0
    for spin in (1, 2):
        z = [(2*j - spin, j*j + spin) for j in times]
        u, v = (sum(w*c for w, c in zip(weights, col)) for col in zip(*z))
        form += u*u + v*v
        wrong += u*u - v*v
        for j, k in pairs:
            m[j, k] += dot(z[j], z[k])
    require(read(m) == form > 0 and wrong < form, "adjoint of the signed sum")


def check_separation():
    # A non-product joint law. The two time moments and the mixed moment
    # of one common law must be taken before summing over the nodes.
    samples = [(Q(5, 4), Q(7, 4), Q(1, 7)), (Q(9, 5), Q(6, 5), Q(6, 7))]
    require(sum(p for _, _, p in samples) == 1, "unit mass")
    count = 0
    for n, a, e in product((2, 3, 4, 8, 16, 64, 512), (Q(1, 11), Q(9)), (-3, 0, 8)):
        r, tau = n**5, Q(1, n**4)
        # Two diagonal entries, each with four directional terms.
        flux = -sum(-a*e/4 for _ in range(8))/2
        require(flux == a*e, "orientation or time spin trace")
        m = {}
        for j, k in pairs:
            total = 0
            for x, y, p in samples:
                s = tau * (times[j]*x + times[k]*y)
                require(2*tau <= s <= 12*tau <= 1, "positive separation")
                boundary = Q(1, r*r)
                near = Q(n, r*r) * (1/s**2 - 1)
                far = r*r*s**3
                require(boundary <= Q(1, n**10) and 0 <= near <= Q(1, n),
                        "near power")
                require(0 <= far <= Q(1728, n*n), "far power")
                total += p * (flux + n**37*s - n**41*s*s + boundary + near + far)
            m[j, k] = total
        require(abs(read(m)-flux) <= 49*(Q(1, n**10)+Q(1, n)+Q(1728, n*n)),
                "arbitrarily large Taylor coefficients")
        count += 1
    return count


if __name__ == "__main__":
    check_price()
    check_conjugation()
    count = check_separation()
    print(f"PASS 512 error vertices, all-pairs false positive, spin trace and {count} rational scale tests")
