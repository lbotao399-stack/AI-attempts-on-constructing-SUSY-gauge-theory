"""Exact finite tests for repeated adjoint-overlap Ward insertions.

The shared test functions at Wilson commit bcab9f846facaf12ea3e7710ca2e48fc4c0719f9
are finite algebra and stencil calculations only. No probability or uniform
mass, volume or cutoff estimate follows from these checks.
"""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from runpy import run_path

from sympy import I, Matrix, diag, eye, kronecker_product, simplify, sqrt

shared = run_path(
    str(
        Path(__file__).resolve().parents[1]
        / "november_majorana_transfer_20261201"
        / "check_wilson_repeated_dec23.py"
    )
)
check = shared["check"]
axes = range(4)


def donor():
    gamma = [
        Matrix([[0, 0, 0, -I], [0, 0, -I, 0], [0, I, 0, 0], [I, 0, 0, 0]]),
        Matrix([[0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0]]),
        Matrix([[0, 0, -I, 0], [0, 0, 0, I], [I, 0, 0, 0], [0, -I, 0, 0]]),
        Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]),
    ]
    j = kronecker_product(eye(2), Matrix([[0, 1], [-1, 0]]))
    chir = diag(1, 1, -1, -1)
    charge = j.inv() * chir
    shared["spin"](gamma, charge, j, 3)
    force, clover = shared["stencils"](gamma, 3)
    shared["translation"](gamma, charge, clover, 3)
    return gamma, force, clover


def half_overlap(gamma, force, clover):
    # On the fourth roots of unity compare the site stencil sums
    # with the original half-overlap Fourier multiplier, exactly.
    sines = (0, 1, 0, -1)
    cosines = (1, 0, -1, 0)
    for k in product(axes, repeat=4):
        s = [sines[x] for x in k]
        d = [1 - cosines[x] for x in k]
        c2 = [1 - F(x, 2) for x in d]
        w = sqrt(1 + 2 * sum(a * b for a, b in combinations(d, 2)))
        check("polar norm", w**2 == (sum(d) - 1) ** 2 + sum(x * x for x in s))

        def phase(offset, k=k):
            return I ** (sum(x * y for x, y in zip(k, offset)) % 4)

        for j in axes:
            gau = sum(v * phase(t) for (mu, nu, t), v in force.items() if mu == nu == j)
            check("force phase", gau == 2 * c2[j] * (sum(d) - d[j]))
        for (rho, mu), row in clover.items():
            for j in (rho, mu):
                g = sum(v * phase(t) for (nu, t), v in row.items() if nu == j)
                target = I * (s[rho] * c2[mu] if j == mu else -s[mu] * c2[rho])
                check("clover phase", g == target)
        for m in (F(0), F(1, 4), F(1)):
            for j in axes:
                y = c2[j] * sum(
                    2 * d[i] - (1 - m) * s[i] ** 2 / w for i in axes if i != j
                )
                lo = c2[j] * sum(2 * d[i] - (1 - m) * s[i] ** 2 for i in axes if i != j)
                hi = 2 * c2[j] * (sum(d) - d[j])
                check("half multiplier", y >= lo and hi >= y)
            if m == 1:
                check("zero kernel mark", (1 - m) / w == 0)
    for mu, nu in product(axes, repeat=2):
        if mu != nu:
            check(
                "opposite derivative", gamma[mu] * gamma[nu] * gamma[mu] == -gamma[nu]
            )
    for j in range(13):
        m = F(j, 12)
        check("mass lower", F(3, 2) * (2 - (1 - m) / 2) == F(9, 4) + 3 * m / 4)
    check("Cauchy lower", 4 * F(1, 18) ** 2 / F(1, 2) == F(2, 81))
    # A finite normalization test at the exact first nontrivial symbol.
    omega = sqrt(3)
    flat = (eye(4) + (eye(4) + I * (gamma[0] + gamma[1])) / omega) / 2
    check(
        "literal overlap", simplify(flat.H * flat - (flat + flat.H) / 2) == eye(4) * 0
    )
    check("nonzero scalar", simplify(flat.trace() - 2 - 2 / omega) == 0)


def runs(site, p):
    x, y, z, t = site
    state = [0] * 4
    result = []
    for i, n in zip(
        (1, 2, 0, 3, 0, 3), (y, z, max(x - p, 0), max(t - p, 0), min(x, p), min(t, p))
    ):
        chunk = set()
        for _ in range(n):
            chunk.add((tuple(state), i))
            state[i] += 1
        result.append(chunk)
    check("six runs", tuple(state) == site)
    return result


def exclusive():
    p = 12
    points = list(product((3 * p, 3 * p + 1), repeat=4))
    data = {v: runs(v, p) for v in points}
    all_bonds = {v: set.union(*data[v]) for v in points}
    for group in combinations_with_replacement(points, 3):
        exclusive = False
        for i, v in enumerate(group):
            other = set.union(*(all_bonds[u] for j, u in enumerate(group) if j != i))
            if any(chunk.isdisjoint(other) for chunk in data[v][-2:]):
                exclusive = True
        check("triple coincidences", exclusive == (len(set(group)) != 1))
    # The face example with adjacent descendants at y and y+1.
    # In the long common depth band, retain staggered subintervals.
    p = 25
    a = (0, 500 * p, 4 * p, 0)
    b = (0, 500 * p + 1, 300 * p, 0)
    c = (0, 500 * p + 2, 300 * p, 0)
    r = sum(a)

    def indexed(site):
        groups = runs(site, p)
        return {sum(v): (v, axis) for v, axis in set.union(*groups[:4])}

    left, middle, right = map(indexed, (a, b, c))
    for depth in range(r - 10 * p, r - 8 * p):
        check("incoming common", left[depth] == middle[depth] == right[depth])
    for depth in range(r + 4 * p, r + 8 * p):
        (u, i), (v, j) = middle[depth], right[depth]
        check("parallel neighbours", i == j == 2 and v[1] == u[1] + 1)
    d = 4 * p // 5
    lo = r + 4 * p
    for x, y in product(range(lo + d, lo + 2 * d), range(lo + 3 * d, lo + 4 * d)):
        u, v = middle[x][0], right[y][0]
        check("stagger", sum(abs(i - j) for i, j in zip(u, v)) >= y - x >= d)
    for beta in range(3, 32):
        check("margin", beta**14 // 5 > beta**10 > beta**6)
    for root in range(2, 24):
        beta = root**4
        g = F(2, root**2)
        for mass in (F(1, root), F(2, root), F(1)):
            check("four slots", g * g / mass <= F(4, root**3))
            check("crossed slots", g * g / (mass * mass) <= F(4, root**2))
            check("diagonal cubic", g / (4 * beta) == g**3 / 16)


if __name__ == "__main__":
    shared["run_shared"](-1)
    half_overlap(*donor())
    exclusive()
    counts = shared["counts"]
    print("Overlap repeated PASS", sum(counts.values()), dict(counts))
