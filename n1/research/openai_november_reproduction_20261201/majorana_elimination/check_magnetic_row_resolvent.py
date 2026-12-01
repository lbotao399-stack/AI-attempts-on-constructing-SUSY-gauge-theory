"""Enclose the complete spin-summed magnetic CAR coefficient in rational arithmetic."""
from fractions import Fraction
from itertools import product
from math import comb


def cosine_moment(degree):
    """The circle mean of (2 cos k)^degree."""
    return 0 if degree % 2 else comb(degree, degree // 2)


def two_axis_moment(degree):
    return cosine_moment(degree) ** 2


def product_moment(degree):
    """Mean of t1*t2*(t1+t2)^degree, with t_i=2 cos k_i."""
    return 4 * degree * two_axis_moment(degree) // (degree + 2)


def clover_moment(degree):
    return (16 * two_axis_moment(degree) + 4 * two_axis_moment(degree + 1)
            - 2 * two_axis_moment(degree + 2) + 4 * product_moment(degree)
            - product_moment(degree + 1))


def add_axis(first, degree):
    return sum(comb(degree, i) * first[i] * cosine_moment(degree - i)
               for i in range(degree % 2, degree + 1, 2))


def direct_moment(degree, offsets):
    # Binomially distribute powers of a three-axis sum, independent of the
    # two-axis diagonal identity used in the full enclosure.
    n = degree
    return sum(comb(n, i) * comb(n-i, j) * cosine_moment(i + offsets[0])
               * cosine_moment(j + offsets[1]) * cosine_moment(n-i-j)
               for i in range(n+1) for j in range(n-i+1))


def check_low_moments(moments):
    for degree in range(10):
        expected = 0
        for a, b, (di, dj, weight) in product(
            range(2), range(2), ((0, 0, 4), (1, 0, -1), (0, 1, -1))
        ):
            expected += (2**(2-a-b) * weight
                         * direct_moment(degree, (a+di, b+dj)))
        assert moments[degree] == expected


def coefficients(time_order, space_order):
    # time_order and space_order are even truncation orders for the two
    # geometric series. S=t1+t2+t3, T=S+t0.
    assert time_order % 2 == space_order % 2 == 0
    size = time_order + space_order
    clover = [clover_moment(n) for n in range(size)]
    moments = [add_axis(clover, n) for n in range(size)]
    check_low_moments(moments)
    temporal = [sum(comb(n, q) * cosine_moment(n-q) * 8**(time_order-1-n)
                    for n in range(q, time_order, 2))
                for q in range(time_order)]
    mixed = [sum(c * moments[q+l] for q, c in enumerate(temporal))
             for l in range(space_order)]
    # The four-axis return moment is the convolution of two two-axis laws.
    tail = Fraction(sum(comb(time_order, i) * two_axis_moment(i)
                        * two_axis_moment(time_order-i)
                        for i in range(0, time_order+1, 2)), 8**time_order)
    return mixed, tail


def enclosure(mass, time_order, mixed, tail):
    spatial_denominator = 8 + 2*mass
    reading = Fraction()
    for coefficient in reversed(mixed):
        reading = (coefficient + reading) / spatial_denominator
    lower = 9 * reading / 8**time_order
    upper = lower + 72/(1+mass) * (tail + (6/spatial_denominator)**len(mixed))
    return lower, upper


def check_centered_weights():
    count = 0
    for t, x in product((12, 13, 24, 57, 128),
                        (Fraction(1, 8), Fraction(4, 5), Fraction(31, 32),
                         Fraction(999, 1000), Fraction(10000, 10001))):
        ratio = x**t
        h = x**(t-1) * (1-x*x) * (1-ratio) / (2*(1+ratio**3))
        coth = (1+ratio)/(1-ratio)
        c = 3 + Fraction(2, 3)*(1-Fraction(1, t*t))
        sinh_u_squared = (1-ratio)**2/(4*ratio)
        sinh_e = (1/x-x)/2
        sinh_te = (1/ratio-ratio)/2
        assert t*h*(c+coth*coth) == (2*t*sinh_e/sinh_te
            * (1+(c-3)*sinh_u_squared/(1+4*sinh_u_squared)))
        assert t*h <= Fraction(31, 120) and t*h*(c+coth*coth) <= 2
        assert (c-3)*t*t/4 == Fraction(t*t-1, 6)
        count += 1
    print(f'{count} exact two-orientation centered weights and joint scalar bounds')


def main():
    time_order, space_order = 640, 58
    mixed, tail = coefficients(time_order, space_order)
    bands = []
    for mass in (Fraction(-1, 2592), Fraction(0), Fraction(1, 2592)):
        low, high = enclosure(mass, time_order, mixed, tail)
        band = (int(100000*low), -((-100000*high)//1))
        print(f'm={mass}: {band[0]}/100000 <= magnetic CAR <= {band[1]}/100000')
        bands.append(band)
    assert bands == [(223715, 223731), (223679, 223695), (223643, 223659)]
    check_centered_weights()


if __name__ == '__main__':
    main()
