"""Exact tests for the degree comparison, physical quotient and finite grid.

Uses only integer and rational arithmetic. No evaluation of exp is needed.
The scalar checks stop before the exact inequality 1+x <= exp(x).
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod
from random import Random

counts = Counter()


def require(label, cond):
    if not cond:
        raise AssertionError(label)
    counts[label] += 1


def polynomial(bare, z, cap=None):
    """Coefficients of the product of bare[i] + z * X."""
    if cap is None:
        cap = len(bare)
    c = [1] + [0]*cap
    for a in bare:
        for i in reversed(range(1, cap+1)):
            c[i] = c[i]*a + z*c[i-1]
        c[0] *= a
    return c


def test_flux():
    rng = Random(18371873)
    for n in range(9):
        for rep in range(15):
            p = rng.choice([1, 2, 3, 5])
            a = [rng.choice([0, 1, 2, 3, 7, 31])**p for _ in range(n)]
            if rep == 0:
                a = [0]*n
            if rep == 1:
                a = [5]*n
            z, L = rng.randint(1, 13), F(rng.randint(1, 19), rng.randint(1, 7))
            w = L*z
            c = polynomial(a, z)
            direct = [0]*(n+1)
            frac = [w/(x+w) for x in a]
            f = [rng.randrange(-20, 21) for _ in range(n+1)]
            edge = F(0)
            for bit in product((False, True), repeat=n):
                k = sum(bit)
                y = prod(z if m else x for m, x in zip(bit, a))
                direct[k] += y
                flow = sum((f[k]*q+L*(1-q)*f[k-1] for m, q in zip(bit, frac) if m), F(0))
                edge += y*flow
            require("full subset expansion", direct == c)
            require("signed flux", sum(frac)*sum(x*y for x, y in zip(c, f)) == edge)
            require("moment", sum(k*y for k, y in enumerate(c)) ==
                    sum(F(z, x+z) for x in a)*sum(c))
            for q in range(n+2):
                mean = sum(F(z, x+z) for x in a)
                require("one insertion", mean*sum(c[:q+1]) <= (q+1)*sum(c[:q+2]))
                require("factorial moments", mean**q*c[0] <= factorial(q)*sum(c[:q+1]))
                if sum(frac) >= q:
                    for k in range(q+1):
                        if k < q:
                            require("adjacent", (q-k)*c[k] <= L*(k+1)*c[k+1])
                        require("binomial", c[k] <= comb(q, k)*L**(q-k)*c[q])
                    require("top", sum(c[:q+1]) <= (1+L)**q*c[q])
                if sum(F(z, x+z) for x in a) <= q:
                    require("tail", sum(c) <= (q+1)*sum(c[:q+1]))
                H = F(5, 2)
                require("rescale", sum(polynomial(a, H*z)[:q+1]) <= H**q*sum(c))


def test_physical():
    levels = sorted({F(j, k) for k in [3, 5, 8, 11, 17, 29] for j in range(k+1)})
    for a in levels:
        for v in [F(1, 2), F(49, 100), F(2, 9), F(1, 50), F(1, 2**100)]:
            x = a+v*(1-a)
            y = a+2*v*(1-a)
            z = x*x/y
            B = a*a + v*v
            r = v*v/B
            require("linear step", 0 < x <= y <= 2*x)
            require("rising", (z-a)*y == (v*(1-a))**2)
            require("chord", z >= a and 2*z >= a+v)
            require("cap", z*z <= a*a+2*v*v)
            require("local upper", z*z <= (1+r)*B)
            require("local lower", B <= (1+r)**2*z*z)
            if a == 0:
                require("singular equality", B == (1+r)**2*z*z)


def test_crossings():
    rng = Random(3051873)
    # z is the fourth power of the threshold. Everything below is scaled
    # by a common integer denominator, which cancels from all comparisons.
    for n in [1, 8, 15, 16, 17, 20, 32, 48, 65, 96]:
        for rep in range(38):
            z = 2**rng.randrange(10, 110)
            if rep < 3:
                a = [[1]*n, [z]*n, [z*(2**30)]*n][rep]
            elif rep == 3:
                # Count exactly 16 on the initial grid for 32 equal heights.
                a = [z]*n
            else:
                a = [2**rng.randrange(0, z.bit_length()+8) for _ in range(n)]
            J = 0
            while 16*min(a)*2**J < n*z:
                J += 1
            crossed = []
            for j in range(J+1):
                # Check the exact threshold comparison using integer products.
                den = [x*2**j+z for x in a]
                D = prod(den)
                if z*sum(D//x for x in den) <= 16*D:
                    crossed.append(j)
                    break
            require("bounded stopping", len(crossed) == 1)
            j = crossed[0]
            q = 16
            R = sum(polynomial(a, z, q))
            if j == 0:
                require("first equality or below", R <= D <= 17*R)
            else:
                den0 = [x*2**(j-1)+z for x in a]
                P = prod(den0)
                require("previous failure", z*sum(P//x for x in den0) > 16*P)
            # D = 2^(jn) times the determinant at the chosen radius.
            require("comparison upper", R*2**(n*j) <= 2**(q*j)*D)
            require("comparison lower", 2**(q*j)*D <= 17*3**q*R*2**(n*j))
            require("root constant", 17*3**q < 13**8)
            if n == 32 and rep == 3:
                require("tie kept", j == 0)


def test_constant():
    require("integer constant", 46**8 < factorial(16) < 47**8)
    for r in [8, 16, 24, 40]:
        # r indexes n=4^r equal slots with squared threshold/level odds 2^-r.
        n, d = 4**r, 2**r
        s = F(n, d+1)
        a = sum(F(comb(n, k), d**k) for k in range(17))
        require("large equal level", s**16 <= factorial(16)*a)
        if r >= 16:
            require("no smaller integer", s**16 > 46**8*a)


def test_cells():
    rng = Random(304165)
    for rep in range(145):
        a = [F(rng.randrange(0, 100), rng.randint(1, 50)) for _ in range(21)]+[F(0)]
        b = [x*F(2**rng.randint(0, 28)*rng.randint(100, 200), 100) for x in a]
        # Append an exact nontrivial boundary and a null atom.
        a += [F(1), F(0)]
        b += [F(2**13), F(0)]
        k = [next(i for i in range(31) if y <= 2**i*x) for x, y in zip(a, b)]
        require("boundary bin", k[-2:] == [13, 0])
        direct = paired = full = F(0)
        for i in range(31):
            x = sum((r for r, l in zip(a, k) if l == i), F(0))
            y = sum((r for r, l in zip(b, k) if l == i), F(0))
            full_part = sum((r*r/s for r, s, l in zip(a, b, k) if s and l == i), F(0))
            p = x*x/y if y else F(0)
            require("bucket", y <= 2**i*x <= 2*y)
            require("local square", x/2**i <= p <= full_part <= 2*x/2**i)
            direct += x/2**i
            paired += p
            full += full_part
        require("global square", direct <= paired <= full <= 2*direct)


if __name__ == "__main__":
    test_flux()
    test_physical()
    test_crossings()
    test_cells()
    test_constant()
    print("PASS", sum(counts.values()), "exact checks")
    print(dict(sorted(counts.items())))
