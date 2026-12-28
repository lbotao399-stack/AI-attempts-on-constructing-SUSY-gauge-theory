"""Issue 305. Li Botao, operator. OpenAI Codex GPT-6 /root.

Exact momentum derivatives, spin traces and pointwise inequalities for
overlap_ward_mass_symbol_dec28.md. Uses SymPy Gaussian rationals and
NumPy object arrays. No numerical momentum sampling.
"""

from itertools import combinations
from functools import cache
from math import comb, prod
from fractions import Fraction
from sympy.polys.rings import ring
from sympy.polys.domains import QQ_I
import sympy as sy
from sympy.physics.matrices import msigma
import numpy as np


def check(statement):
    if not statement:
        raise ArithmeticError("failed certificate")


S, *gens = ring("a0,a1,a2,a3,s0,s1,s2,s3,E", QQ_I)
a, s, E = gens[:4], gens[4:8], gens[8]
i = S(sy.I)
r = range(4)
one = sy.eye(2)
z = sy.zeros(2)
sig = [-sy.I * msigma(j) for j in (1, 2, 3)] + [one]
ep = sy.Matrix([[0, 1], [-1, 0]])


def mat(x):
    return np.array([[S(y) for y in row] for row in x.tolist()], dtype=object)


eye = mat(sy.eye(4))
G = [mat(z.row_join(x).col_join(x.H.row_join(z))) for x in sig]
C = mat(sy.diag(-ep, ep))
Gam = mat(sy.diag(1, 1, -1, -1))
eps = mat(ep)


def scale(c, M):
    return np.array([[c * e for e in row] for row in M], dtype=object)


def flip(M):
    return Gam @ M @ Gam


def T(nu, D, H):
    return G[nu][:2, 2:].T @ eps @ (C @ D @ (-C) @ H.T)[2:, :2].T


A, B, C3, C4 = [sum(prod(lst) for lst in combinations(a, k)) for k in (1, 2, 3, 4)]
m = A - 1
W = 1 + 2 * B
q = [1 - x for x in a]
h = [1 - x / 2 for x in a]
gams = sum((scale(s[j], G[j]) for j in r))
w = scale(m, eye) + scale(i, gams)
wm = flip(w)


# Absorb the external half cosine into each transition vertex.
def tangent(mu, sgn):
    return scale(h[mu], G[mu]) + scale(-sgn * i * s[mu] / 2, eye)


def AA(mu):
    v = tangent(mu, 1)
    return scale(E, v) + flip(v) @ w


def BB(mu):
    v = tangent(mu, -1)
    return scale(E, v) + wm @ flip(v)


def radial(nu):
    return s[nu] * (A - a[nu])


def diffw(nu):
    return scale(s[nu], eye) + scale(i * q[nu], G[nu])


# Numerator of D1(k,0) with denominator 2 E^3.
def diag(nu):
    return scale(-i, scale(E**2, diffw(nu)) - scale(radial(nu), w))


# Numerator of cos(k_mu/2) times the incoming derivative of
# D1(k,-k,mu), denominator 2 E^3 (1+E)^2. The external cosine
# is held fixed and the midpoint vertex is differentiated.
def upper(mu, nu):
    v = tangent(mu, 1)
    t = scale(radial(nu), v) + scale(E, flip(v) @ diffw(nu))
    if mu == nu:
        dv = scale(-s[mu] / 4, G[mu]) - scale(i * h[mu] / 2, eye)
        t += scale(E**2, dv) + scale(E, flip(dv) @ w)
    return scale(E * (E + 1), t) - scale((2 * E + 1) * radial(nu), AA(mu))


# tr(C_-^{-1} (U-U^T))/2.
def trace(U):
    return U[0, 1] - U[1, 0]


# Clear E^4(1+E)^2(E+m). The common Wilson divisor is external.
def derive():
    t = ex = S.zero
    for mu in r:
        H = scale(i, gams @ G[mu] - scale(s[mu], eye))
        v = (scale(E + m, eye) + scale(i, gams)) @ BB(mu)
        for nu in r:
            t = t - 2 * i * trace(T(nu, upper(mu, nu), H))
            b = scale(E + 1, T(nu, diag(nu), H)) + scale(E**2, T(nu, AA(nu), H).T)
            ex = ex + trace(b @ v[2:, 2:])

    return t * E * (E + m), ex


@cache
def rem(pows):
    out = E ** (pows[-1] % 2) * W ** (pows[-1] // 2)
    return out * prod((x * (2 - x)) ** (j // 2) for x, j in zip(a, pows[:4]))


def reduce(f):
    groups = {}
    for p, c in f.items():
        check(all(j % 2 == 0 for j in p[4:8]))
        k = p[4:]
        groups[k] = groups.get(k, S.zero) + S.from_dict({p[:4] + (0,) * 5: c})
    return sum(t * rem(g) for g, t in groups.items())


def mass(A, B, C3, C4, E):
    return (
        8 * A**3 * B
        + 2 * A**3 * C3
        - 6 * A**3 * E
        - 2 * A**2 * B**2
        - 11 * A**2 * B * E
        - 32 * A**2 * B
        - 14 * A**2 * C3
        + 4 * A**2 * C4
        + 12 * A**2 * E
        + 2 * A * B**2 * E
        - 22 * A * B**2
        + 12 * A * B * C3
        + 4 * A * B * E
        + 12 * A * B
        - 9 * A * C3 * E
        + 18 * A * C3
        + 12 * A * C4 * E
        - 4 * A * C4
        + 32 * B**2 * E
        + 96 * B**2
        - 12 * B * C3 * E
        - 48 * B * C4
        + 48 * B * E
        + 48 * B
        - 24 * C4 * E
        - 24 * C4
    )


def color():
    # Column j in generator i equals the cross product of axes i and j.
    basis = sy.eye(3)
    ad = [
        sy.Matrix.hstack(*(basis[:, i].cross(basis[:, j]) for j in range(3)))
        for i in range(3)
    ]
    for j in range(3):
        check(
            sum((ad[k] * ad[j] * basis[:, k] for k in range(3)), sy.zeros(3, 1))
            == 2 * basis[:, j]
        )
        check(
            sum((ad[j] * ad[k] * basis[:, k] for k in range(3)), sy.zeros(3, 1))
            == sy.zeros(3, 1)
        )
        for col in range(3):
            check(
                sum(ad[j][k, t] * ad[t][k, col] for t in range(3) for k in range(3))
                == -2 * int(j == col)
            )
            check(
                sum(ad[k][j, t] * ad[t][k, col] for t in range(3) for k in range(3))
                == 2 * int(j == col)
            )


def integer_terms(p):
    out = {}
    for powers, c in p.items():
        check(c.y == 0 and c.x == int(c.x) and not any(powers[4:]))
        out[powers[:4]] = int(c.x)
    return out


def box(p, d):
    current = integer_terms(p)
    for axis in r:
        out = {}
        for powers, v in current.items():
            j = powers[axis]
            check(0 <= j <= d)
            for k in range(j, d + 1):
                label = powers[:axis] + (k,) + powers[axis + 1 :]
                out[label] = out.get(label, 0) + v * 2**j * comb(d - j, k - j)
        current = out
    check(min(current.values()) >= 0)
    return sum(1 for v in current.values() if v > 0)


def weights():
    p = mass(A, B, C3, C4, S.zero)
    b = mass(A, B, C3, C4, S.one) - p
    return p, b


def main():
    color()
    t, e = derive()
    f = reduce(t + e)
    p, b = weights()
    check(len(f) == 647 and f == 2 * W * (p + E * b))
    print(
        "color, midpoint derivative and exchange trace, no odd sine terms,",
        len(f),
        "monomials",
    )
    print(
        "positive box entries",
        box(p, 4),
        box(b, 3),
        box((12 * A**2 + 96 * B + 24 * A * B) * W - p - b, 4),
    )
    check(box(p, 4) == 585 and box(b, 3) == 204)

    def mean(f):
        return sum(
            c * prod(Fraction(comb(2 * j, j), 2**j) for j in powers)
            for powers, c in integer_terms(f).items()
        )

    check(mean(p) == Fraction(501, 2) and mean(b) == 57)
    print("unweighted means", mean(p), mean(b))


if __name__ == "__main__":
    main()
