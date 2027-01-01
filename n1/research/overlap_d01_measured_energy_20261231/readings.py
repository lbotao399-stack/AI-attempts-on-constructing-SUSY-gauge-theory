"""Exact finite tests for centering, signed integration, contact and scan order."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def check(s):
    if not s:
        raise ArithmeticError("failed finite control")


def boxes():
    tests = 0
    for n in range(1, 18):
        for b in range(n + 2):
            displacements = {j % n for j in range(-b, b+1)}
            ball = {j for j in range(n) if min(j, n-j) <= b}
            check(ball == displacements and len(ball)**4 <= min((2*b+1)**4, n**4))
            tests += 1
    return tests


def sign(i, w):
    return (-1)**(bin(i & w).count("1"))


def paths():
    # Two tips per close group and two groups per root.
    tests = failures = 0
    for roots, v in product(range(1, 9), (Q(0), Q(1, 8), Q(1, 4))):
        size = 4 * roots
        table = [[sign(3*(i//4)+1+(i//2)%2, w) + v*sign(3*(i//4)+3, w)
                  for i in range(size)] for w in range(32)]
        G = [[sum(row[i]*row[j] for row in table)/len(table)
              for j in range(size)] for i in range(size)]
        cap = 1 + v*v
        for i, row in enumerate(G):
            for j, x in enumerate(row):
                if i//4 != j//4:
                    check(x == 0)
                else:
                    check(x == (cap if i//2 == j//2 else v*v))
            check(sum(map(abs, row)) <= 2*cap + 4*v*v)
        for j in range(7):
            z = [Q(1) if not j else Q((i+j)*(i+2) % (j+3), j+2) for i in range(size)]
            budget = (2*cap + 4*v*v)*sum(x*x for x in z)
            linked = sum(sum(x*y for x, y in zip(z, r))**2 for r in table)/len(table)
            aligned = sum(sum(x*abs(y) for x, y in zip(z, r))**2 for r in table)/len(table)
            check(0 <= linked <= budget)
            failures += aligned > budget
            tests += 1
    check(failures > 0)
    return tests, failures


def sea(h, m):
    return m**h[0] * prod((1+m*m*v*v)/(1+Q(v*v)) for v in h[1])


def variation(x):
    return sum(abs(a-b) for a, b in zip(x, x[1:]))


def readings():
    fields = [(k, l) for k in (0, 2, 4) for l in ((0,), (1, 1, 5), (2, 7), (1, 3, 16))]
    tests = strict = 0
    for t in (Q(1, 2), Q(1, 8), Q(1, 32)):
        eta = t
        grid = [t*q for q in (0, Q(1, 13), Q(1, 4), Q(1, 4), Q(4, 5), 1)]
        Z = [sum(sea(h, m) for h in fields) for m in grid]
        inc = 1-Z[0]/Z[-1]
        spent = 0
        for h in fields:
            d = [sea(h, m) for m in grid]
            u = d[-1]-d[0]+inc*d[-1]
            spent += u
            slopes = sorted(set(h[1])) + ([None] if h[0] else [])
            for case, b in product(range(6), (0, -1, 1, Q(-2, 3))):
                H = D = C = worst = raw = tuned = 0
                for i, l in enumerate(slopes):
                    f, k = Q(i+1, i+2), Q(3-case+i, 5)
                    w = [1/(m*m) if m else None for m in grid] if l is None else [
                        l*l/(1+l*l*m*m) for m in grid]
                    H += d[-1]*w[-1]*f*f
                    D += k*k
                    C += f*f
                    path = [0] + [j for j in range(1, 5) if (case+i+j)%3] + [5]
                    A = [(-m*z*r if r is not None else 0)*f*k
                         for m, z, r in zip(grid, d, w)]
                    B = [(1-m)*x + b*z*f*k for m, z, x in zip(grid, d, A)]
                    J = [B[j]*Z[0]/Z[j] for j in path]
                    x, y = variation([B[j] for j in path]), variation(J)
                    worst += max(x, y)
                    raw += x
                    tuned += y
                S = (d[-1]*D+H)/2
                V = (d[-1]-d[0])*D/eta + eta*H
                check(worst <= V+(t+inc)*S+u*(C+D)/2)
                strict += worst > max(raw, tuned)
                tests += 1
        check(spent == 2*(Z[-1]-Z[0]))
    check(strict > 0)
    return tests, strict


if __name__ == "__main__":
    print("periodic intervals", boxes())
    print("signed path sums, failures with adapted signs", *paths())
    print("scans, strict per-height comparisons", *readings())
