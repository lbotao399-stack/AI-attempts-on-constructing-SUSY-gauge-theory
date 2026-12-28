"""Finite checks for the original Euler and broken Ward formulas.

Run with OPENBLAS_NUM_THREADS=1, Python >= 3.11 and NumPy.
The exterior code is the direct bit-set product from the original law
packet. The numerical checks are separate from its exact arithmetic.
"""
import itertools
import math
import random
import runpy
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
U02 = HERE.parent / "mass_gap_u02_original_law_20261228"
word = runpy.run_path(str(U02 / "test_law.py"))["word"]
counts = Counter()


def check(name, result):
    if not result:
        raise AssertionError(name)
    counts[name] += 1


def close(name, a, b, tolerance=2e-12):
    error = np.max(np.abs(a - b))
    if not error <= tolerance:
        raise AssertionError((name, error))
    counts[name] += 1


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def move(a, d, t):
    return tuple(tuple(x+t*y for x, y in zip(row, vel, strict=True))
                 for row, vel in zip(a, d, strict=True))


def wedge(u, v):
    return tuple(tuple(x*b - y*a for a, b in zip(u, v, strict=True))
                 for x, y in zip(u, v, strict=True))


def slope(f, bound):
    # Coefficient of t at zero by forward interpolation of the whole word.
    z = f(0)
    return sum(Fraction((-1)**(i+1)*math.comb(bound, i), i) * (f(i) - z)
               for i in range(1, bound+1))


def source_exact():
    rng = random.Random(19492026)
    for n in (2, 4, 6, 8):
        def row():
            return tuple(rng.randint(-2, 2) for _ in range(n))

        units = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
        for rank in range(0, n+1, 2):
            for trial in range(3):
                a = tuple((0,)*n for _ in range(n))
                for i in range(0, rank, 2):
                    a = move(a, wedge(units[i], units[i+1]), 1+i)
                d = move(wedge(row(), row()), wedge(row(), row()), 1)
                u, v, shift = row(), row(), row()
                eq = tuple(dot(shift, col) for col in zip(*a))
                for k in range(n+3):
                    b, c = (tuple(row() for _ in range(k)) for _ in range(2))
                    if trial == 1 and k > 1:
                        b = (b[1],) + b[1:]
                    if trial == 2 and k == n-rank:
                        b = units[rank:]
                        check("saturation", word(a, b) != 0)
                    rows = sum(word(a, b[:j]+(c[j],)+b[j+1:]) for j in range(k))
                    kinetic = sum(d[i][j]*word(a, b+(units[i], units[j]))
                                  for i in range(n) for j in range(n))
                    check("one half", kinetic % 2 == 0)
                    exact = slope(lambda t: word(move(a, d, t), move(b, c, t)), n)
                    check("moving action and rows", exact == rows + kinetic//2)
                    for t in (-5, 1, 7):
                        check("exterior change", word(move(a, wedge(u, v), t), b)
                              == word(a, b) + t*word(a, b+(u, v)))
                    contact = dot(u, shift)*word(a, b) - sum(
                        dot(y, shift)*word(a, b[:j]+(u,)+b[j+1:]) for j, y in enumerate(b))
                    all_rows = (u,) + b
                    direct = sum((-1)**j * dot(y, shift) *
                                 word(a, all_rows[:j]+all_rows[j+1:])
                                 for j, y in enumerate(all_rows))
                    check("left deletion", direct == contact)
                    check("odd action first", contact + word(a, b+(eq, u)) == 0)
                    check("even move", word(a, (v, u)+b) == word(a, b+(v, u)))
                    check("vacuum singular", rank == n or word(a, ()) == 0)


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
BASIS = 1j*PAULI
GEN = -BASIS/2
ID2 = np.eye(2, dtype=complex)
Z2 = 0*ID2
GAMMA = [np.block([[Z2, -b], [b, Z2]]) for b in BASIS]
GAMMA.append(np.block([[Z2, ID2], [ID2, Z2]]))
G5 = np.diag([1, 1, -1, -1])
SPIN_J = np.kron(ID2, BASIS[1])
C = -SPIN_J @ G5


def dag(a):
    return a.conj().T


def arc(i, t):
    return np.cos(t/2)*ID2 + 2*np.sin(t/2)*GEN[i]


def ad(u):
    return np.array([[-np.trace(a @ u @ b @ dag(u)).real/2 for b in BASIS] for a in BASIS])


def clifford_and_flow():
    for a, b in itertools.product(range(3), repeat=2):
        close("physical generator", np.trace(GEN[a]@GEN[b]), -0.5*(a == b))
    for mu, nu in itertools.product(range(4), repeat=2):
        x, y = GAMMA[mu], GAMMA[nu]
        close("Clifford", x@y + y@x, 2*(mu == nu)*np.eye(4))
        close("symmetric C gamma", (C@x).T, C@x)
        comm = (x@y-y@x)/2
        close("shift transpose", comm.T@C, -C@comm)
    rng = np.random.default_rng(120526)
    for _ in range(24):
        u = arc(0, rng.normal()) @ arc(1, rng.normal()) @ arc(2, rng.normal())
        for a in range(3):
            for t in (0.2, -0.8, 1.9):
                close("transport divergence", ad(arc(a, t)@u)[a], ad(u)[a])
            h = 1e-5
            close("reverse", (dag(arc(a, h)@u)-dag(arc(a, -h)@u))/(2*h),
                  -dag(u)@GEN[a], 4e-11)
            w = arc((a+1) % 3, rng.normal())
            loop = lambda t: arc(a, t)@u@w@dag(arc(a, t)@u)@w
            close("repeated path", (loop(h)-loop(-h))/(2*h),
                  GEN[a]@loop(0) - u@w@dag(u)@GEN[a]@w, 1.1e-10)
    for n in (2, 4, 6, 12):
        x, y = (rng.normal(size=(n, 4)) + 1j*rng.normal(size=(n, 4)) for _ in range(2))
        seam = np.ones((n, 1))
        seam[-1, 0] = -1

        def central(z):
            return (seam*np.roll(z, -1, axis=0) - np.roll(seam*z, 1, axis=0))/2

        close("AP transpose", np.sum(central(x)*y), -np.sum(x*central(y)))
        close("endpoint seam", (seam*x)*(seam*y), x*y)


def actual_response():
    # Site order, spin order, colour order, and all four negative AP wraps.
    sites = list(itertools.product(range(2), repeat=4))
    links = list(itertools.product(sites, range(4)))
    rng = np.random.default_rng(198)
    ident = np.eye(len(sites)*12)
    gauge = {edge: arc(0, rng.normal()*2e-4) @ arc(1, rng.normal()*2e-4)
             @ arc(2, rng.normal()*2e-4) for edge in links}

    def lift(m):
        return np.kron(np.eye(16), np.kron(m, np.eye(3)))

    chir, charge = lift(G5), lift(C)

    def ahead(x, mu):
        y = list(x)
        y[mu] = 1 - y[mu]
        return tuple(y)

    for x in sites:
        for i, j in itertools.combinations(range(4), 2):
            p = (gauge[x, i] @ gauge[ahead(x, i), j]
                 @ dag(gauge[ahead(x, j), i]) @ dag(gauge[x, j]))
            # Positive collar witness at v = 1.
            check("active", 240**2*(2-np.trace(p).real) < 1)

    def hop(e, block):
        x, mu = e
        y = ahead(x, mu)
        r, c = 12*sites.index(x), 12*sites.index(y)
        sl = (slice(r, r+12), slice(c, c+12))
        return sl, (-1)**x[mu]*np.kron(np.eye(4), block)

    def piece(mu, t):
        return -(t+dag(t))/2 + lift(GAMMA[mu]) @ ((t-dag(t))/2)

    def kernel(u):
        shifts = np.zeros((4, *ident.shape), dtype=complex)
        for e in links:
            sl, block = hop(e, ad(u[e]))
            shifts[e[1]][sl] = block
        return chir @ (3*ident + sum(piece(i, t) for i, t in enumerate(shifts)))

    def massless(h):
        energy, vectors = np.linalg.eigh(h)
        s = (vectors*np.sign(energy)) @ dag(vectors)
        return (ident + chir@s)/2

    h = kernel(gauge)
    close("Wilson star", h, dag(h))
    ev, vec = np.linalg.eigh(h)
    check("sign ball", np.max(np.abs(1-ev**2/256)) < 1023/1024)
    d = massless(h)
    close("skew", (charge@d).T, -charge@d)
    close("GW", d@chir+chir@d, 2*d@chir@d)
    # The divided difference is zero on both same-sign blocks.
    opposite = np.sign(ev[:, None]) != np.sign(ev[None, :])
    loewner = np.divide(np.sign(ev[:, None])-np.sign(ev[None, :]),
                        ev[:, None]-ev[None, :], out=np.zeros_like(h.real), where=opposite)
    for mu, a in itertools.product(range(4), range(3)):
        edge = (sites[-1], mu)
        u = gauge[edge]
        du = GEN[a]@u
        dad = np.array([[-np.trace(b@du@c@dag(u) + b@u@c@dag(du)).real/2
                         for c in BASIS] for b in BASIS])
        close("axis", dad[a, :], 0)
        t = np.zeros_like(h)
        sl, block = hop(edge, dad)
        t[sl] = block
        dh = chir @ piece(mu, t)
        dd = chir@vec @ (loewner*(dag(vec)@dh@vec)) @ dag(vec)/2
        step = 1e-5
        hp, hm = (kernel(gauge | {edge: arc(a, dt)@u}) for dt in (step, -step))
        close("Wilson response", dh, (hp-hm)/(2*step), 2e-10)
        close("sign response", dd, (massless(hp)-massless(hm))/(2*step), 1.1e-9)
        close("CD response", (charge@dd).T, -charge@dd)
        close("linear GW", dd@chir+chir@dd, 2*(dd@chir@d+d@chir@dd))
        check("nonlocal response", np.linalg.norm(dd[:12, :]) > 1e-7)


def guard_checks():
    verifier = runpy.run_path(str(HERE/"verify.py"))
    roster = verifier["sources"]()
    check("pins", (len(roster), sum(len(names) for _, names in roster.values())) == (202, 1362))
    check("closure", "XuGap.actualU1_euler_and_Ward" in roster["MicroscopicEuler"][1])
    try:
        verifier["pin"](HERE/"MicroscopicEuler.lean", "0"*40)
    except ValueError:
        check("wrong pin", True)
    else:
        raise AssertionError("invalid source accepted")


if __name__ == "__main__":
    guard_checks()
    source_exact()
    clifford_and_flow()
    actual_response()
    print(f"PASS {sum(counts.values())} exact and numerical checks in {len(counts)} groups.")
    print(dict(sorted(counts.items())))
