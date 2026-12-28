#!/usr/bin/env python3
"""Finite controls for gap_energy_rate_dec28.md, issue 305.

OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
Run with python3 -I -B -W error. No continuum estimates are tested.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


COUNTS = Counter()


def check(group, condition):
    if not condition:
        raise AssertionError(group)
    COUNTS[group] += 1


def current_scaling():
    w, descent = F(7, 2), F(29, 10)
    for q, n, k in product(range(1, 17), range(11), range(1, 7)):
        cost = (w-4)*(q+n)+4*(q+n)-descent*n
        check("normalized current", cost == w*q+F(3, 5)*n)
        check("two nested gradients", 2*k*(w-3)*q == k*q)
        check("removal of mean", 1+2*k == (1+2*k)//2*2+1)
    for order, n, p in product(range(7), (1, 2, 3, 5, 8), range(15)):
        K = order+2
        rho = F(1, 10*n)
        original = -(K-order)*(p+n)+(K+7+rho)*n+(F(6, 5)+2*rho)*p
        tail = (7+order+rho)*n-(K-order-F(6, 5)-2*rho)*p
        check("mollifier differences", original == tail)
        check("summable differences", K-order-F(6, 5)-2*rho > 0)


def reflected_correlations():
    # An exact positive sum of paired exponential sequences on 0<t<d.
    # The arguments are integers, the weights and bases rational.
    for d, z in product((36, 50, 72), (F(1, 2), F(3, 4), F(1, 1))):
        vals = [z**s+z**(d-s) for s in range(d+1)]
        for t in range(1, d):
            check("antiperiod and inversion", vals[d-t] == vals[t])
        for n in range(7):
            co = [(-1)**(n-i)*comb(n, i) for i in range(n+1)]
            for t in range(1, d//2-n):
                p = sum(co[i]*co[j]*vals[2*t+i+j]
                        for i, j in product(range(n+1), repeat=2))
                q = sum((-1)**(2*n-j)*comb(2*n, j)*vals[2*t+j]
                        for j in range(2*n+1))
                check("double difference", p == q)
                check("Gram sign", p >= 0)
                check("sum of squares", p == z**(2*t)*(1-z)**(2*n)
                      + z**(d-2*t-2*n)*(1-z)**(2*n))
        for n in range(1, 13):
            for t in range(1, d//2-n+1):
                delta = sum((-1)**(n-j)*comb(n, j)*vals[t+j] for j in range(n+1))
                check("left-half signs", (-1)**n*delta >= 0)
    # Positive Hankel form alone need not give a decreasing function.
    for r in (2, 3, 5):
        check("symmetry needed", (r**2*r**4-r**3*r**3 == 0) and r**4 > r**2)


def taylor():
    # The jets at sigma have sign (-1)^(j+1), possibly zero.
    # The separated far integrand need not have that sign.
    for n, d, y, shift in product(range(1, 14), (1, 2, 4), range(7), range(3)):
        sigma = F(1, d)
        s = F(y, 6)*sigma
        top = F(0)
        far = F(0)
        for j in range(n):
            h = (-1)**(j+1)*(j*j+shift)
            near = (-1)**(shift+j)*sigma**(-3-j)
            power = (s-sigma)**j/F(factorial(j))
            check("backwards Taylor sign", h*power <= 0)
            far += (h-near)*power
            top += abs(near*power)
        check("one-sided removal", far <= top)
        check("lower interval cost", top*sigma <= 3*sigma**(-2))
    for n, rho in product(range(1, 151), (F(0), F(1, 16), F(1, 8))):
        a = F(4, n+3)
        check("near exponent", -2+a*(2+rho) == -2+(8+4*rho)/F(n+3))
        check("far exponent", 2-a*(n+1) == -2+F(8, n+3))
        if not rho:
            check("balanced powers", -2+2*a == 2-a*(n+1))
            if n == 2:
                check("second-order case", -2+2*a == -F(2, 5))
        if n >= 83:
            check("loss one tenth", -2+a*(2+rho) <= -F(19, 10))


def mul(x, y):
    a, b, c, d = x
    r, s, t, u = y
    return (a*r-b*s-c*t-d*u, a*s+b*r+c*u-d*t,
            a*t-b*u+c*r+d*s, a*u+b*t-c*s+d*r)


def inv(x):
    a, b, c, d = x
    return (a, -b, -c, -d)


def conjugate(g, x):
    return mul(mul(g, x), inv(g))


def seams():
    I = (1, 0, 0, 0)
    a = (0, 1, 0, 0)
    b = (0, 0, 1, 0)
    check("magnetic seam", mul(a, b) == tuple(-q for q in mul(b, a)))
    group = [tuple(i if j == k else 0 for j in range(4))
             for i, k in product((-1, 1), range(4))]
    group += [tuple(F(i, 2) for i in v) for v in product((-1, 1), repeat=4)]
    for g, U in product((a, b), group):
        change = conjugate(inv(g), U)
        check("exit link gauge fixing", mul(U, inv(conjugate(g, change))) == I)
        check("seam corner", conjugate(a, conjugate(b, U)) ==
              conjugate(b, conjugate(a, U)))
        for V in group:
            c = mul(inv(conjugate(g, U)), V)
            cp = mul(inv(U), conjugate(inv(g), V))
            check("central bump argument", c[0] == cp[0])
            check("collar Haar permutation", conjugate(g, cp) == c)
            check("unchanged center", conjugate(g, I) == I)


def pressure():
    # Four-volume ratio, each residue class, and an exact geometric model.
    for step, start, gain in product(range(1, 6), range(1, 7), (1, 2)):
        B = 3**step
        contraction = F(1, B**(4-gain))
        value = F(5, 2)
        for j in range(21):
            old = start+step*j
            new = old+step
            error = F(7, 3**(gain*old))
            nxt = (value+error)/B**4
            check("weighted recurrence", nxt*3**(gain*new) ==
                  contraction*(value*3**(gain*old)+7))
            check("uniform bound", 0 <= nxt*3**(gain*new) <=
                  F(5, 2)*3**(gain*start)+7*contraction/(1-contraction))
            value = nxt
    for m, k in product(range(-24, 25), (F(398, 399), 1, F(400, 399))):
        check("positive and negative parts", 4*k*abs(m) ==
              4*k*m+8*k*max(-m, 0))


if __name__ == "__main__":
    for suite in (current_scaling, reflected_correlations, taylor, seams, pressure):
        suite()
    print(f"{sum(COUNTS.values()):,} finite checks across {len(COUNTS)} groups")
    print("Arithmetic, discrete correlations and seam identities only.")
