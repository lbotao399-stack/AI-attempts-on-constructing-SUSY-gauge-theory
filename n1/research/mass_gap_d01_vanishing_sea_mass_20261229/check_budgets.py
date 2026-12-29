"""Rational checks of exponents, label allocations and truncated recurrences."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


counts = Counter()


def require(label, condition):
    if not condition:
        raise ArithmeticError((label, counts[label]))
    counts[label] += 1


def compositions(n, k):
    if k == 1:
        if n > 0:
            yield n,
        return
    for first in range(1, n-k+2):
        for rest in compositions(n-first, k-1):
            yield (first,) + rest


def names():
    for n in range(1, 14):
        for k in range(1, n+1):
            total = direct = 0
            for shape in compositions(n, k):
                left, allocations = n, 1
                for size in shape:
                    allocations *= comb(left, size)
                    left -= size
                require("ordered allocations", allocations*prod(map(factorial, shape)) == factorial(n))
                values = [(-1)**(j+q) * (j+3*q+1) for j, q in enumerate(shape)]
                total += allocations*prod(x*factorial(r) for x, r in zip(values, shape))
                direct += prod(values)
            require("Cauchy product", total == factorial(n)*direct)
    for k in range(1, 17):
        for n in range(k, 32):
            w = F(comb(n, k)*factorial(k), n**k)
            next_w = F(comb(n+1, k)*factorial(k), (n+1)**k)
            require("finite names", 0 < w <= next_w <= 1)


def truncate(L, p, depth, degree):
    # Truncated positive series against the closed polynomial majorant.
    # Use integer units of 1/(128*p*L^depth) for the linear envelope.
    def mul(a, b):
        return [F(0)] + [sum(a[j]*b[n-j] for j in range(1, n)) for n in range(1, degree+1)]

    h = F(1, 128*p*L**depth)
    coeff = [F(0), h] + [F(0)]*(degree-1)
    for _ in range(depth):
        g = sum(coeff[2:])
        require("hit", p*sum(coeff) <= F(1, 2))
        require("increment", g <= 16*p*h*h)
        nonlinear = [F(0)]*(degree+1)
        powers = coeff[:]
        for _k in range(2, degree+1):
            powers = [p*x for x in mul(powers, coeff)]
            nonlinear = [x+y for x, y in zip(nonlinear, powers)]
        require("geometric majorant", sum(nonlinear) <= 2*p*sum(coeff)**2)
        # The degree-one product uses its distinguished L ratio, all other
        # degrees the maximal C*L = L^2/2 from the nonlinear induction.
        h *= L
        coeff = [F(0), h] + [L*L*x/2+y for x, y in zip(coeff[2:], nonlinear[2:])]
    require("terminal", sum(coeff[2:]) <= 16*p*h*h)


def exponents():
    eta = F(1, 32)
    for ratio in (-1+2*eta, -1+2*eta+F(3, 4), -1):
        require("strict recurrence ratios", ratio < 0)
    for u in range(2, 2050):
        r = u//2
        require("two label decay", -3*F(u-r, 4)+2*eta*r <= -F(u, 4))
    for K in range(49):
        v0 = 32*(K+1)
        for v in range(v0, v0+32):
            for u in ((v-1)**2, (v-1)**2+1, v*v):
                require("height margin", K*v+v <= u//8)
    # An exponent pair (alpha,beta) means a^alpha R^beta before counting sites.
    def after_roots(bare, gamma, degree, masses=0):
        return (degree*bare+masses-4, degree*gamma+masses-4)

    odd = F(3, 5)
    gauge = F(6, 5)
    require("ordinary", after_roots(F(5, 2), odd, 2) == (1, -F(14, 5)))
    require("extra mass compulsory", after_roots(F(3, 2), odd, 2)[0] == -1)
    require("charge rescue", after_roots(F(3, 2), odd, 2, 1) == (0, -F(9, 5)))
    require("local means", after_roots(4, gauge, 1, 1) == (1, -F(9, 5)))
    require("two local averages", after_roots(4, gauge, 2) == (4, -F(8, 5)))
    require("near paths", 1-4*F(1, 20) == F(4, 5))
    require("long paths", 1+8-4 > F(4, 5))


def need_scalar():
    # Simple model of a removable pressure factor. Exact binomial convolution
    # confirms that Taylor coefficients through order n agree for the quotient.
    for n in range(1, 14):
        for scale in (1, 21, 10**7):
            scalar = [F(0) if i%2 else F(scale**(i//2), factorial(i//2)) for i in range(n+1)]
            a, b = [F(1, 3**i) for i in range(n+1)], [F((-1)**i, 5**i) for i in range(n+1)]

            def mul(f, g):
                return [sum(f[i]*g[k-i] for i in range(k+1)) for k in range(n+1)]

            def quotient(f, g):
                q = []
                for i in range(n+1):
                    q.append((f[i]-sum(q[j]*g[i-j] for j in range(i)))/g[0])
                return q

            require("pressure extraction", quotient(a, b) == quotient(mul(scalar, a), mul(scalar, b)))


if __name__ == "__main__":
    names()
    exponents()
    need_scalar()
    for L, p, depth, degree in product((3, 9, 27), (1, 17, 149), (3, 8), (3, 6, 10)):
        truncate(L, p, depth, degree)
    print("PASS", dict(counts))
