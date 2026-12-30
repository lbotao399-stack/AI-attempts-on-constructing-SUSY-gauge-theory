"""Integer-flux examples of the local transport projection on a four-torus.

This is a finite quadrature, not the smooth bundle proof or a Wilson index code.
The diagonal SU(2) example has an invariant complex line and its conjugate.
All six first Chern sums can therefore be evaluated by polar overlaps.
"""

from itertools import combinations, product
import math
import numpy as np

PAIRS = list(combinations(range(4), 2))
CORNERS = np.array(list(product((0, 1), repeat=4)))
E = np.eye(4, dtype=np.int64)
COUNT = 0


def check(test, key):
    global COUNT
    if not np.all(test):
        raise ValueError(key)
    COUNT += int(np.size(test))


def edge(x, i, n, flux):
    """Argument on the link u_i(x) mapping the endpoint fiber to the initial one."""
    v = x % n
    ans = np.zeros(v.shape[:-1])
    for (a, b), m in zip(PAIRS, flux):
        if m and i == b:
            ans += m * v[..., a]
        if m and i == a:
            ans -= m * n * v[..., b] * (v[..., a] == n - 1)
    return ans * (2 * math.pi / n**2)


def corner_transports(roots, n, flux):
    # Lexicographically earlier continuous corner first. Each reverse arc is its inverse.
    sites = roots[:, None, :] + CORNERS
    z = len(CORNERS)
    k = np.ones((len(roots), z, z), dtype=complex)
    bonds = np.stack([edge(sites, i, n, flux) for i in range(4)], axis=-1)
    col = np.array([8, 4, 2, 1])
    for x, y in combinations(range(z), 2):
        cur = x
        angle = np.zeros(len(roots))
        for axis in range(4):
            direction = CORNERS[y, axis] - CORNERS[x, axis]
            if direction == 1:
                angle += bonds[:, cur, axis]
                cur += col[axis]
            elif direction == -1:
                cur -= col[axis]
                angle -= bonds[:, cur, axis]
        check(cur == y, "path")
        k[:, x, y] = np.exp(1j * angle)
        k[:, y, x] = k[:, x, y].conj()
    return k / z


def section(roots, n, flux):
    k = corner_transports(roots, n, flux)
    val, vec = np.linalg.eigh(k)
    check(val[:, -1] > 0.95, "line")
    check(np.max(np.abs(val[:, :-1]), axis=1) < 0.05, "rest")
    check(np.sum((val**2 - val)**2, axis=1)*2 < 1e-4, "two-color HS defect")
    v = vec[:, :, -1]
    check(np.abs(np.sum(np.abs(v)**2, axis=1) - 1) < 1e-12, "unit vector")
    return v


def links(v, n, active, axis):
    # A plane of centers is periodic in the two active directions. At adjacent
    # centers match only the eight points that coincide in physical space.
    i = active.index(axis)
    a = v.reshape(n, n, len(CORNERS))
    b = np.roll(a, -1, axis=i)
    z = (a[..., CORNERS[:, axis] == 1].conj() * b[..., CORNERS[:, axis] == 0]).sum(axis=-1)
    check(abs(z) > 0.45, "nonvanishing polar map")
    return z / abs(z)


def plaquettes(a, b):
    return a * np.roll(b, -1, axis=0) * np.roll(a, -1, axis=1).conj() * b.conj()


def plane(n, flux, axes, transverse):
    u, v = axes
    xy = np.indices((n, n)).reshape(2, -1).T
    roots = np.broadcast_to(np.array(transverse), (n**2, 4)).copy()
    roots[:, [u, v]] = xy
    vec = np.concatenate([section(roots[i:i+384], n, flux) for i in range(0, len(roots), 384)])
    a = links(vec, n, axes, u)
    b = links(vec, n, axes, v)
    p = plaquettes(a, b)
    arg = 2 * math.pi * flux[PAIRS.index(axes)] / n**2
    check(abs(p - np.exp(1j * arg)) < 4e-12, "translated curvature, including seams")
    check(np.abs(np.angle(p)) < math.pi / 4, "no angle ambiguity")
    c = float(np.angle(p).sum()) / (2 * math.pi)
    check(abs(c - round(c)) < 3e-10, "integer on slice")
    # The polar link for the conjugate line is exactly the complex conjugate.
    # A common spin sign across a seam does not change a face.
    a[-1, :] *= -1
    b[:, -1] *= -1
    check(abs(plaquettes(a, b) - p) < 1e-13, "flat spin seam")
    return round(c)


def second(f):
    return -2 * (f[0]*f[5] - f[1]*f[4] + f[2]*f[3])


def torus(n, flux):
    check(2 * math.sin(math.pi * max(map(abs, flux)) / n**2) < 1/120, "admission")
    got = tuple(plane(n, flux, axes, [n-1, 1, n-2, 0]) for axes in PAIRS)
    check(got == flux, "all planes")
    check(second(got) == second(flux), "direct sum with conjugate")
    print(f"n={n} flux={got} c2={second(got)}")
    return got

def straight_three(n, flux):
    # The straight fine product at spacing 1/(3n) gives the same coarse link,
    # including the exceptional wrap-around link.
    rng = np.random.default_rng(79271)
    roots = rng.integers(0, n, size=(2048, 4))
    for i in range(4):
        roots[:1024, i] = n - 1
        a = sum(edge(3 * roots + j*E[i], i, 3*n, flux) for j in range(3))
        b = edge(roots, i, n, flux)
        check(abs(np.exp(1j*(a-b))-1) < 1e-13, "three refinements")


def main():
    first = (1, 0, 0, 0, 0, 1)
    straight_three(30, first)
    low, high = torus(30, first), torus(90, first)
    check(low == high and second(high) == -2, "nontrivial refinement")
    test = (1, 1, -1, 1, 1, -1)
    straight_three(30, test)
    check(second(torus(30, test)) == 6, "mixed planes")
    check(second(torus(30, (0, 0, 0, 0, 0, 0))) == 0, "flat")
    print(f"PASS {COUNT} scalar tests of the projected line, seams and integer sums")


if __name__ == "__main__":
    main()
