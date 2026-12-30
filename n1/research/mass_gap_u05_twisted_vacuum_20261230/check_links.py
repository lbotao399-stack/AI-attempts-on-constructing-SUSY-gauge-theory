"""Check the literal four-dimensional seam conventions on binary tetrahedral links.

The scaled quaternions and traces are integers. The matrices of twice the
Wilson operator have small Gaussian integer entries. Every comparison is exact.
"""

from functools import cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import runpy

plane = runpy.run_path(str(Path(__file__).with_name("check_plane.py")))
np, gamma, grading = (plane[k] for k in ("np", "GAMMAS", "GRADING"))
check = plane["check"]
axes = range(4)
colors = range(3)
sides = list(combinations(axes, 2))
n = 4
sites = list(product(range(n), repeat=4))
links = list(product(sites, axes))
basis = [tuple(2 * (i == j) for i in axes) for j in axes]
one, i1, i2, i3 = basis
omega = (i1, i2, one, one)


def negative(a):
    return tuple(-x for x in a)


group = basis + [negative(a) for a in basis] + list(product((1, -1), repeat=4))


@cache
def mul(a, b):
    # Coordinates in the order 1, i sigma_1, i sigma_2, i sigma_3, scaled by two.
    w, x, y, z = a
    t, u, v, r = b
    raw = [w*t-x*u-y*v-z*r, w*u+x*t-y*r+z*v, w*v+y*t-z*u+x*r, w*r+z*t-x*v+y*u]
    c = tuple(k // 2 for k in raw)
    check(all(k % 2 == 0 for k in raw) and c in group, (a, b, raw))
    return c


@cache
def inv(a):
    w, x, y, z = a
    return (w, -x, -y, -z)


@cache
def turn(a, b):
    return mul(mul(a, b), inv(a))


@cache
def adj(a):
    images = [turn(a, v) for v in basis[1:]]
    check(all(y in group[:8] and not y[0] for y in images), "adjoint basis")
    return np.array([v[1:] for v in images], int).T // 2


@cache
def spin(S, mu, last, u):
    if not last:
        return adj(u)
    return adj(mul(u, omega[mu])) if mu in S else -adj(u)


@cache
def step(x, mu):
    return x[:mu] + ((x[mu] + 1) % n,) + x[mu+1:]


@cache
def rho(x, mu):
    return x[:mu] + (n - 1 - x[mu],) + x[mu+1:]


def seam(S, x, mu, u):
    return turn(omega[mu], u) if mu in S and x[mu] == n-1 else u


def trace(U, S, x, mu, nu):
    def path(a, b):
        return mul(U[x, a], seam(S, x, a, U[step(x, a), b]))

    return mul(path(mu, nu), inv(path(nu, mu)))[0]


def paste(U, V, a):
    def read(x, mu):
        if mu == a and x[a] in (n//2 - 1, n-1):
            return one
        if x[a] < n//2:
            return U[x, mu]
        if mu == a:
            return inv(V[rho(step(x, a), a), a])
        return V[rho(x, a), mu]

    return {(x, mu): read(x, mu) for x, mu in links}


def predicted(U, V, S, a, x, mu, nu):
    if a in (mu, nu) and x[a] in (n//2 - 1, n-1):
        tangent = nu if mu == a else mu
        y = step(x, a) if x[a] == n-1 else x
        return mul(U[y, tangent], inv(seam(S, x, a, V[y, tangent])))[0]
    if x[a] < n//2:
        return trace(U, S - {a}, x, mu, nu)
    mate = rho(step(x, a) if a in (mu, nu) else x, a)
    return trace(V, S - {a}, mate, mu, nu)


@cache
def hop(S, mu, last, u):
    return np.kron(-grading @ (np.eye(4) - gamma[mu]), spin(S, mu, last, u))


def row(U, S, x, mu):
    return hop(S, mu, x[mu] == n-1, U[x, mu])


def cut(S, a, last):
    if not last:
        return np.kron(-np.eye(4) - gamma[a], np.eye(3))
    signs = [(-1 if a >= 2 or c == a else 1) if a in S else 1 for c in colors]
    return np.kron(-np.eye(4) + gamma[a], np.diag(signs))


def paired_row(U, V, S, a, x, mu):
    y = step(x, mu)
    if mu == a and x[a] in (n//2 - 1, n-1):
        return cut(S, a, x[a] == n-1)
    if x[a] < n//2:
        return row(U, S - {a}, x, mu)
    if mu == a:
        return -row(V, S - {a}, rho(y, a), a).conj().T
    return -row(V, S - {a}, rho(x, a), mu)


def run():
    check(len(group) == len(set(group)) == 24, "group")
    check(mul(i1, i2) == negative(mul(i2, i1)), "noncommuting lifts")
    for a, b in product(group, repeat=2):
        check(np.array_equal(adj(mul(a, b)), adj(a) @ adj(b)), "color action")
    rng = Random(3051686)
    U = {e: rng.choice(group) for e in links}
    V = {e: rng.choice(group) for e in links}
    g = {x: rng.choice(group) for x in sites}
    cases = cells = hops = 0
    counts = [0, 0, 0]
    for a in axes:
        W = paste(U, V, a)
        rotation = np.kron(-gamma[a] @ grading, np.eye(3))
        mass = 6 * np.kron(grading, np.eye(3))
        check(np.array_equal(rotation.conj().T @ mass @ rotation, -mass), "diagonal")
        for flags in product((False, True), repeat=4):
            S = frozenset(mu for mu in axes if flags[mu])
            cases += 1
            Wg = {(x, mu): mul(mul(g[x], W[x, mu]), inv(seam(S, x, mu, g[step(x, mu)])))
                  for x, mu in links}
            for x in sites:
                for mu, nu in sides:
                    p = trace(W, S, x, mu, nu)
                    if p != trace(Wg, S, x, mu, nu) or p != predicted(U, V, S, a, x, mu, nu):
                        raise RuntimeError(("cell", S, a, x, mu, nu))
                    cells += 1
                    if a in S and a < 2 and x[a] == n-1 and a in (mu, nu):
                        counts[0] += p != predicted(U, V, S - {a}, a, x, mu, nu)
            for x, mu in links:
                y = step(x, mu)
                entry = row(W, S, x, mu)
                c = spin(S, mu, x[mu] == n-1, Wg[x, mu])
                d = adj(g[x]) @ spin(S, mu, x[mu] == n-1, W[x, mu]) @ adj(g[y]).T
                check(np.array_equal(c, d), ("gauge", S, a, x, mu))
                if x[a] >= n//2:
                    entry = rotation.conj().T @ entry
                if y[a] >= n//2:
                    entry = entry @ rotation
                want = paired_row(U, V, S, a, x, mu)
                check(np.array_equal(entry, want), ("hop", S, a, x, mu))
                if a in S and a == mu and x[a] == n-1:
                    counts[1] += int(not np.array_equal(entry, cut(S - {a}, a, True)))
                counts[2] += int(np.any(c != np.diag(np.diag(c))))
                hops += 1
    check((cases, cells, hops) == (64, 98304, 65536), "coverage")
    check(all(counts), "inactive control")
    print(f"PASS {cases} axis and seam choices, {cells} plaquettes, {hops} forward blocks")
    print("sensitivity to omitted color twist, spin change, color mixing", *counts)


if __name__ == "__main__":
    run()
