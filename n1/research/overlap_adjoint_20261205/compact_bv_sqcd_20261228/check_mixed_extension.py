"""A soluble dyadic shell model for mixed_extension.md, using exact rationals.

A generalized free scalar on a line has kernel |x-y|^-2. Use the pair at
0,s and probes at L,2L. Local outputs through b are the unit and
:phi d^j phi:/j!, j+2 <= b, with a distinguished root. The probes
give a Vandermonde system. Only finite shell sums are tested.
"""
from fractions import Fraction as F
from functools import cache
from unittest import TestCase, main


def moment(j, L):
    L = F(L)
    return (j+1)*(F(1, 4)+F(1, 2**(2+j)))/L**(4+j)


def connected(s, L):
    L = F(L)
    return 1/L**2/(2*L-s)**2+1/(2*L)**2/(L-s)**2


def kernel(s, L):
    return 1/(s*L)**2+connected(s, L)


@cache
def inverse(b):
    n = b-1
    rows = [[moment(j, 2+i) for j in range(n)]+[F(i == j) for j in range(n)]
            for i in range(n)]
    for i in range(n):
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for j in range(n):
            if i != j:
                rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i], strict=True)]
    return tuple(tuple(row[n:]) for row in rows)


@cache
def projection(s, b):
    vals = [connected(s, 2+i) for i in range(b-1)]
    local = [sum(x*y for x, y in zip(row, vals, strict=True)) for row in inverse(b)]
    return (1/s**2, *local)


def value(P, L):
    return P[0]/L**2+sum(x*moment(j, L) for j, x in enumerate(P[1:]))


def test(s):
    return 1/(1-s)


def jet(s):
    return sum(s**j for j in range(7))


def extension(N, split, b, L=F(3, 2), b0=4):
    # All shells through N, high-order local projection only for k>split.
    total = F(0)
    for k in range(2, N+1):
        s = F(1, 2**k)
        main_value = kernel(s, L) if k <= split else value(projection(s, b), L)
        total += s*(test(s)*main_value - jet(s)*value(projection(s, b0), L))
    return total


class TestExtension(TestCase):
    def test_measured_local_outputs(self):
        # The local monomials are exactly separated by the chosen probes.
        count = 0
        for b in (4, 5, 8, 10):
            for k in range(2, 15):
                s = F(1, 2**k)
                P = projection(s, b)
                for L in range(2, b+1):
                    self.assertEqual(value(P, F(L)), kernel(s, F(L)))
                    count += 1
                for j, x in enumerate(P[1:]):
                    self.assertLess(abs(x), 30*s**j)
                err = abs(value(P, F(3, 2))-kernel(s, F(3, 2)))
                self.assertLess(err, 10*s**(b-1))
        print(count, "exact measured projections")

    def test_subtraction(self):
        # The raw identity coefficient diverges. The shell differences
        # converge, and increasing b accelerates the same tail replacement.
        N = 22
        self.assertGreater(sum(F(2)**k*test(F(1, 2**k)) for k in range(2, N+1)), 2**N)
        exact = extension(N, N, 4)
        self.assertLess(abs(exact), 1)
        self.assertLess(abs(exact-extension(N-4, N-4, 4)), F(1, 2**(4*(N-4))))
        for split in (3, 5, 9, 13):
            last = F(1)
            for b in (4, 5, 7, 9):
                err = abs(exact-extension(N, split, b))
                self.assertGreater(err, 0)
                self.assertLess(err, last)
                self.assertLess(err, F(20, 2**(split*b)))
                last = err

    def test_high_weight_cost(self):
        # High u=j+2 costs t^(-u-1); the jth coefficient on shell s<t
        # is bounded by O(s^(j+1)), including the shell thickness.
        for split in (3, 6, 9):
            t = F(1, 2**split)
            for b in (6, 8, 10):
                for j in range(3, b-1):
                    A = sum(s*abs(projection(s, b)[j+1])*test(s)
                            for s in (F(1, 2**k) for k in range(split+1, 17)))
                    self.assertLess(A*t**(-j-3), 40*t**(-2))


if __name__ == "__main__":
    main()
