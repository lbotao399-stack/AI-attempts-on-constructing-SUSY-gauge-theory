"""Exact pivot change and conditional reconstruction in the cube rotation group."""
from collections import Counter
from itertools import permutations, product


def check(ok, what):
    if not ok:
        raise ValueError(what)


def group():
    rotations = []
    for p in permutations(range(3)):
        parity = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        for x, y in product((-1, 1), repeat=2):
            signs = x, y, parity*x*y
            rotations.append(tuple(signs[i]*(j == p[i]) for i in range(3) for j in range(3)))
    check(len(set(rotations)) == 24, "group order")
    return rotations


def mat(a, b):
    return tuple(sum(a[3*i+k]*b[3*k+j] for k in range(3)) for i in range(3) for j in range(3))


def check_pivots():
    g = group()
    times = {(i, j): g.index(mat(a, b)) for i, a in enumerate(g) for j, b in enumerate(g)}
    inv = {i: g.index(tuple(a[3*j+i0] for i0 in range(3) for j in range(3)))
           for i, a in enumerate(g)}
    points = range(24)
    seen = set()
    density, first, second, high = Counter(), Counter(), Counter(), Counter()
    # The nonaxial word uses both axial bonds, with its own private pivot z.
    for x, y, z in product(points, repeat=3):
        a = times[x, y]
        xy = times[x, z]
        b = times[xy, inv[y]]
        key = a, b
        check(times[a, inv[y]] == x and times[inv[x], times[b, y]] == z,
              "solve the pivots")
        seen.add((a, b, y))
        u = g[xy][6]
        v = g[inv[y]][0]
        first[key] += u
        second[key] += v
        density[key] += g[a][1]*u*v
        high[key] += g[a][1]*g[a][8]*u*v
    check(len(seen) == 24**3, "bijection")
    check(not any(first.values()) and not any(second.values()), "separate means")
    check(any(density.values()), "retained pair")
    for a, b in product(points, repeat=2):
        check(density[a, b] == 8*g[a][1]*g[b][6], "conditional Haar value")
    # Integer orthogonal basis, keeping its squared norms in counting measure.
    basis = [(1,)*24]+[tuple(a[i] for a in g) for i in range(9)]
    norms = [sum(t*t for t in f) for f in basis]
    for i, f in enumerate(basis):
        for j, h in enumerate(basis):
            check(sum(t*u for t, u in zip(f, h)) == (i == j)*norms[i], "orthogonality")

    def difference(values):
        # Every product of the two norms divides 24^2.
        factors = [(f, h, 576//(norms[i]*norms[j]) *
                    sum(f[a]*h[b]*v for (a, b), v in values.items()))
                   for i, f in enumerate(basis) for j, h in enumerate(basis)]
        return sum(abs(576*values[a, b]-sum(f[a]*h[b]*w for f, h, w in factors))
                   for a, b in product(points, repeat=2))

    check(difference(density) == 0, "moment recovery")
    check(difference(high) > 0, "insufficient-degree control")
    # The square of a single entry of the same random connector.
    check(sum(a[0]**2 for a in g) == 8 and sum(a[0] for a in g) == 0, "one third")
    print(f"PASS {len(seen)} pivot assignments, {len(density)} densities, "
          f"{len(basis)**2} tensor moments, low-degree negative control")


if __name__ == "__main__":
    check_pivots()
