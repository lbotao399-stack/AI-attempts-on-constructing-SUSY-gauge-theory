#!/usr/bin/env python3
"""Finite controls for gap_scaled_slabs_dec28.md, issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026.
Use python3 -I -B -W error. All comparisons are exact.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product


COUNTS = Counter()


def check(name, value):
    if not value:
        raise AssertionError(name)
    COUNTS[name] += 1


def add_term(z, mask, c):
    # Multiply the source polynomial by 1+c*eta_mask. All variables
    # here are even square-zero source variables.
    return [x + (c*z[i ^ mask] if i & mask == mask else 0)
            for i, x in enumerate(z)]


def coeffs():
    # Four full insertions with two slots each. Include crosses
    # between different proper subsets and a full mixed entry.
    z = [1] + [0]*255
    for i in range(8):
        z = add_term(z, 1 << i, 2*i-3)
        z = add_term(z, (1 << i) | (1 << ((i+3) % 8)), (-1)**i*(i+3))
    return add_term(z, 255, 7)


def two_copies(z, y):
    choices = [sum(3 << (2*i) for i in range(4) if mask >> i & 1)
               for mask in range(16)]
    return sum(
        (-1)**i.bit_count() * z[mask] * y[mask ^ 255]
        for i, mask in enumerate(choices))


def scalar_cancellation():
    z = coeffs()
    e = two_copies(z, z)
    check("mixed expectation", e != 0)
    unequal = proper = False
    for shifts in product((-11, 0, 2, 15), repeat=4):
        a = b = z
        for j, c in enumerate(shifts):
            a = add_term(a, 3 << (2*j), c)
            b = add_term(b, 1 << (2*j), c)
        check("same full shift", two_copies(a, a) == e)
        unequal |= two_copies(a, z) != e
        proper |= two_copies(b, b) != e
    check("unequal shifts can fail", unequal)
    check("proper shifts can fail", proper)


def windows():
    # Take delta=1/32, Q=3^(32k). Allow both mesh crossings the
    # full slack in (4). h at b saturates the stated bound.
    for k in range(1, 9):
        Q = 3**(32*k)
        lam = F(1, 3**(16*k))
        for i, j in product(range(k+1), repeat=2):
            u, b = 31*k-i, 33*k+j
            check("scale window", 3**(b-u) <= 3**(4*k))
            h = lam
            cost = 0
            for t in reversed(range(u, b+1)):
                check("coarser smallness", h <= F(1, 3**(8*k)) and 4*3**k*h <= 1)
                cost += h*3**(4*t)
                h *= 9
            check("marked price", cost*8 <= 9*lam*3**(4*b))
            check("volume", cost*8*3**(8*k) <= 9*Q**4)
            check("unmarked price", (32+1)*u < 32*32*k)


def reflection_grid():
    for m in range(1, 400):
        p = 1 << (m.bit_length()-1)
        check("dyadic rounding", p <= m < 2*p)
        centers = [1]
        # Spatial lengths in half pitches on one axis.
        while len(centers) < p:
            edge = 2*len(centers)
            centers += [2*edge-x for x in reversed(centers)]
            check("face separation", centers == list(range(1, 2*edge, 2)))
        check("fill", len(centers)**3*m == p**3*m)
        check("log cost after roots", 2*m**3 <= 16*p**3)
        for j in range(10):
            n = 2**j
            for s in (0, m//2, m-1):
                hits = (s+2*n-1)//m + 1
                check("large cells", m*hits <= 2*n+2*m)
                check("finite end cost", hits*m**4 <= 16*n*p**3 + 2*m**4)
    check("missing direction", 128**3 > 16*128**2)


def tensor(u, v):
    return tuple(i*j for i in u for j in v)


def act(M, x):
    return tuple(sum(i*j for i, j in zip(row, x, strict=True)) for row in M)


def transpose(M):
    return tuple(zip(*M, strict=True))


def norm2(x):
    return sum(i*i for i in x)


def reflected_moments():
    vacuum = (1, 0)
    for v, w, r in product((-2, 0, 3), (-3, 1, 5), (0, F(1, 3), 1)):
        # These matrices need not commute or be self-adjoint.
        A = ((0, v), (w, 2))
        S = ((1, 0), (0, r))
        indices = list(product(range(2), repeat=2))
        T = tuple(tuple(A[i][k]*S[j][l]-S[i][k]*A[j][l]
                        for k, l in indices) for i, j in indices)
        for x in product(range(-2, 3), repeat=2):
            y = tensor(x, vacuum)
            out = act(T, y)
            check("vacuum compression", out[::2] == act(A, x))
            check("compression norm", norm2(act(A, x)) <= norm2(out))
            z = y
            for n in range(1, 9):
                z = act(transpose(T), act(T, z))
                if n & (n-1):
                    continue
                moment = sum(a*b for a, b in zip(y, z, strict=True))
                check("positive moment", moment >= 0)
                check("operator roots", norm2(out)**n <= norm2(y)**(n-1)*moment)


def heat_contour():
    for k in range(2, 17):
        # Ordered time slopes are symmetric about zero.
        slopes = [F(i, k+1) for i in range(1-k, k, 2)]
        for a in range(1, 9):
            y = F(a, 16)
            for sign in (-1, 1):
                o = slopes[::sign]
                gaps = [1+sign*y*o[0]]
                gaps.extend(sign*y*(v-u) for u, v in zip(o, o[1:]))
                gaps.append(1-sign*y*o[-1])
                check("heat budget", sum(gaps) == 2)
                check("split heat", min(gaps) >= 2*y/(k+1))

    for a, b in product(range(-25, 26), range(1, 11)):
        x, y = F(b*b-a*a, b*b+a*a), F(2*a*b, b*b+a*a)
        check("contour damping", (1-x*x+y*y)**2+(2*x*y)**2 == 4*y*y)


def endpoints():
    # Powers are in quarter units. Parameterize r=2^(-4d),
    # E=2^(4j), covering both sides of the transition.
    for A, B in ((24, 28), (26, 30), (24, 32), (30, 34)):
        V = max(A, B-4)
        check("strict high power", V+1 < B)
        for d in range(1, 33):
            high = F(0)
            for j in range(d+32):
                if j <= d:
                    raw = 2**(d*(A+2)) * F(2)**((j-d)*B)
                    check("critical block", raw*F(2)**(-j*B) == F(2)**(d*(A+2-B)))
                else:
                    raw = 2**(d*(A+2)+(j-d)*(V+1))
                    high += raw*F(2)**(-j*B)
                    check("high tail ratio", raw*F(2)**(-j*B) ==
                          F(2)**(d*(A+2-B)+(j-d)*(V+1-B)))
            check("tail sum", high <= F(2)**(d*(A+2-B))/(2**(B-V-1)-1))
            check("log reserve", d+1 <= 2**d)


if __name__ == "__main__":
    for run in (scalar_cancellation, windows, reflection_grid, reflected_moments,
                heat_contour, endpoints):
        run()
    print(f"{sum(COUNTS.values())} finite checks across {len(COUNTS)} groups")
    print("No test of the analytic or regulator limits.")
