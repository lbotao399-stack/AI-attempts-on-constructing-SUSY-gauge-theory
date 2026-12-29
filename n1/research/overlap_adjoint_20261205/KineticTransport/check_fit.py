"""Exact checks of the scalar implications. The analytic maps here are finite fixtures."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

counts = Counter()


def check(name, statement):
    if not statement:
        raise ArithmeticError(name)
    counts[name] += 1


def refit():
    # F_g = displacement + wave/3 + U², F_f = -wave + U²/2.
    # b/a = (1 + slope*displacement)^p/(d+n).
    # Bracket the nonlinear solution independently of fixed point iteration.
    distinct = 0
    for n, slope, p in product((1, 3, 11, 25), (F(-2), F(1, 3), F(2)), (1, 2, 4)):
        rho = F(1, 64*(n+9)**2)
        mass = rho / (32 * 3**(1+n))
        brackets = []
        for d in (1, 3, 9):
            u0 = (n+d)*rho

            def unit(x):
                return (1 - slope*F(7, 6)*x*x)**p / (n+d)

            left, right = F(0), 2*u0
            for iteration in range(32):
                mid = (left+right)/2
                early = mid*unit(mid)
                if early < rho:
                    left = mid
                else:
                    right = mid
                check("bracket", left*unit(left) <= rho <= right*unit(right))
                check("width", right-left == u0/2**iteration)
            brackets.append((left, right))
            x = (left+right)/2
            z = x*x/2
            lam = -x*x-z/3
            check("gauge and wave", lam + z/3 + x*x == -z+x*x/2 == 0)
            check("quadratic", abs(lam)+abs(z) <= 7*u0**2)
            check("bare mass", abs(x*unit(x)/(32*3**(1+n))-mass) < mass/2**29)
            check("cubic", abs(x-u0) <= 64*u0**3)
            check("fixed point", abs(rho/unit(x)-x) < u0/2**29)
            # f'(U) for f = rho/unit. Bound on the whole [0,2u0].
            g = abs(slope)*F(7, 6)
            derivative = u0*p*2*g*(2*u0)/(1-g*(2*u0)**2)**(p+1)
            check("contraction", derivative < F(5, 8))
            check("disk", (1-g*(4*u0)**2)**p >= F(4, 5))
            for first, second in product((-1, 0, 1), repeat=2):
                b = lam*(1+F(first, 399))
                other = b/(1+F(second, 399))
                check("identical bare end", other*(1+F(second, 399)) == b)
                check("history displacement", abs(other) <= F(400, 398)*abs(lam))
        check("different mass coordinates",
              all(a[1] < b[0] for a, b in zip(brackets, brackets[1:])))
        distinct += 1
    check("all nontrivial period tests", distinct == 36)


def modes():
    # Value and derivative of T_j at rational points, using its three-term recursion.
    # Include both endpoints, where a quotient by sin(t) would be undefined.
    sharp = 0
    for i in range(-32, 33):
        x = F(i, 32)
        t0, t1 = F(1), x
        d0, d1 = F(0), F(1)
        for j in range(1, 49):
            check("cosine value", abs(t1) <= 1)
            check("mode derivative", abs(d1) <= j*j)
            check("polynomial identity", (1-x*x)*d1**2 == j*j*(1-t1*t1))
            if abs(x) == 1 and abs(d1) == j*j:
                sharp += 1
            t0, t1, d0, d1 = t1, 2*x*t1 - t0, d1, 2*t1 + 2*x*d1 - d0
    check("sharp endpoint", sharp == 96)
    for p in range(1, 65):
        # Exact geometric derivative tail from its successive differences.
        tail = 2*(p+2)*F(1, 2)**p
        next_tail = 2*(p+3)*F(1, 2)**(p+1)
        check("tail step", tail - next_tail == (p+1)*F(1, 2)**p)
        check("sum of squares", 6*sum(j*j for j in range(1, p+1)) == p*(p+1)*(2*p+1))


def division():
    for v, z, w in product(range(-4, 5), range(-8, 9), range(-8, 9)):
        denominator = 1+F(z, 16)
        numerator = v+F(w, 16)
        eta = F(max(abs(z), abs(w)), 16)
        check("compensated division",
              abs(numerator/denominator-v) <= 2*eta*(1+abs(v)))
    # Different large positive numerical exponentials on the two histories.
    for n in (16, 65, 513):
        raw0 = 3**(2*n)
        raw1 = 3**(2*n+n*n)
        scaled0 = raw0 * F(5, 7)
        scaled1 = raw1 * (F(5, 7)+F(1, 2**n))
        check("different scalars", raw1 > raw0 * 2**n)
        check("own denominator", scaled1/raw1-scaled0/raw0 == F(1, 2**n))
        check("wrong denominator", scaled1/raw0-scaled0/raw0 > 1)

def ward():
    # Both reference determinant signs, arbitrary perturbations of all six entries.
    for c, t, s in product((-2, -1, 1, 2), (-1, 1), (-3, 1)):
        for delta in product((-1, 0, 1), repeat=6):
            e = F(1, 64)
            c1, c2, s1, s2, t1, t2 = (b + e*r for b, r in zip((0, c, s, 0, t, 0), delta))
            det = c1*t2 - c2*t1
            numerator = s2*t1 - s1*t2
            check("margin", abs(det+c*t) <= abs(c*t)/2)
            check("determinant price", abs(det+c*t) <= 4*4*e)
            check("numerator price", abs(numerator) <= 4*4*e)
            result = numerator/det
            mixing = (s1*c2-s2*c1)/det
            check("two equations",
                  s1+mixing*t1+result*c1 == s2+mixing*t2+result*c2 == 0)
            check("residual", abs(result) <= 2*4*4*e/abs(c*t))


if __name__ == "__main__":
    refit()
    modes()
    division()
    ward()
    print("PASS", counts.total(), "rational checks", dict(counts))
