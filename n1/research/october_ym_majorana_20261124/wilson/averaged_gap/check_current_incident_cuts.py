"""Exact half-step Cauchy and log-convex interpolation at physical incident cuts."""

from fractions import Fraction as F
from itertools import product


def transpose(matrix):
    return tuple(zip(*matrix))


def multiply(left, right):
    return tuple(tuple(sum(a*b for a, b in zip(row, column)) for column in transpose(right))
                 for row in left)


def trace_product(*matrices):
    result = matrices[0]
    for matrix in matrices[1:]:
        result = multiply(result, matrix)
    return sum(result[i][i] for i in range(len(result)))


def power(exponent):
    # Half-step exponents are exact because the eigenvalues are rational fourth powers.
    exponent = 4*F(exponent)
    assert exponent.denominator == 1
    return ((F(4, 5)**int(exponent), 0), (0, F(3, 4)**int(exponent)))


def check():
    period = 48
    half = F(1, 2)
    rotation = ((F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))
    spatial = ((F(1, 2), F(2, 3)), (F(2, 3), F(-1, 4)))
    sources = (((1, 2), (-1, 3)), ((1, -2), (1, 3)))
    cases = 0
    for separation in (15, 16, 17):
        b = period-separation-2
        for c in {(b-1)//2, b//2}:
            d = b-c-half
            left_cut = period-2-2*c
            right_cut = period-2-2*d
            assert right_cut.denominator == 1
            assert left_cut+right_cut == 2*separation+1
            for left, right in product(sources, repeat=2):
                mixed = trace_product(power(separation-2), left, power(c),
                                      spatial, power(half), rotation, power(d), transpose(right))

                def squared(offset, current, duration, mark, r):
                    return trace_product(power(offset-2-r), current, power(duration), mark,
                                         power(r), transpose(mark), power(duration), transpose(current))

                def spatial_norm(r):
                    return squared(left_cut, left, c, spatial, r)

                def electric_norm(r):
                    return squared(right_cut, right, d, transpose(rotation), r)

                assert mixed**2 <= spatial_norm(half)*electric_norm(half)
                for norm in (spatial_norm, electric_norm):
                    assert norm(half)**8 <= norm(0)**7*norm(4)
                cases += 1
    return cases


def check_oriented_covariance():
    # For 12 and 10 the parity-even symbol is (1-cos p_2)(1-cos p_0)/D.
    cost = (0, 1, 2, 1)
    base = F(0)
    upper = F(0)
    clover = F(0)
    # Denominator times four-root phases use integer real and imaginary parts.
    cosine, sine = (1, 0, -1, 0), (0, 1, 0, -1)
    for k in product(range(4), repeat=4):
        denominator = 2*sum(cost[i] for i in k)
        if denominator:
            contribution = F(cost[k[2]]*cost[k[0]], denominator*4**4)
            base += contribution
            # Moving the spatial mark to the other endpoint changes
            # e^{ip_0}(e^{-ip_0}-1) to 1-e^{ip_0}.
            upper -= contribution
            p0, p1, p2, _ = k
            # (1+exp(-i p1)) 2i sin(p2) conjugate(D0)/4.
            a = 2*sine[p1]*sine[p2]
            b = 2*(1+cosine[p1])*sine[p2]
            real = a*(cosine[p0]-1)+b*sine[p0]
            clover += F(real, 4*denominator*4**4)
    assert base >= F(1,16) and upper == -base and clover == 0
    return base


if __name__ == "__main__":
    print("Exact physical slice/electric time allocations:", check())
    print("Exact common-root finite-torus covariance:", check_oriented_covariance())
