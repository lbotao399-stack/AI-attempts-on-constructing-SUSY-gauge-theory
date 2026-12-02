"""Exact Haar, cycle and Bessel coefficient checks for the signed response."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def characters():
    previous, current = [], [1]
    for n in range(33):
        if n:
            shifted = [0] + [2*c for c in current]
            for i, c in enumerate(previous):
                shifted[i] -= c
            previous, current = current, shifted
        yield current


def check_angle_measures():
    # q=cos(theta). Circle moments are central binomial, Haar moments Catalan.
    for n, polynomial in enumerate(characters()):
        circle = Q(0)
        haar = Q(0)
        for k in range(0, n+1, 2):
            moment = Q(comb(k, k//2), 2**k)
            circle += polynomial[k]*moment
            haar += polynomial[k]*moment/(1+k//2)
        assert circle == int(n % 2 == 0)
        assert haar == int(n == 0)
        assert circle-haar == int(n % 2 == 0 and n != 0)


def check_squares(period):
    origin = (0,)*4
    directions = [(j,s) for j in range(4) for s in (-1,1)]
    for length in range(1,5):
        faces = set()
        for walk in product(directions, repeat=length):
            site = origin
            vertices = [site]
            edges = []
            for axis, sign in walk:
                new = list(site)
                new[axis] = (new[axis]+sign) % period
                new = tuple(new)
                edges.append(frozenset((site,new)))
                vertices.append(new)
                site = new
            if site == origin and len(set(vertices[:-1])) == length and len(set(edges)) == length:
                faces.add(frozenset(edges))
        assert len(faces) == (24 if length == 4 else 0)


def bessel_product_coefficient(p, q, k):
    return sum(Q(1, factorial(i)*factorial(p+i)*factorial(k-i)*factorial(q+k-i))
               for i in range(k+1))


def check_bessel_ratios():
    for n in range(1,17):
        for k in range(15):
            middle = bessel_product_coefficient(n,n,k)
            outer = bessel_product_coefficient(n-1,n+1,k)
            assert outer/middle == Q(k+n,k+n+1)
    for n in range(1,34):
        frequencies = list(range(1-n,n,2))
        assert len(frequencies) == n and max(map(abs,frequencies)) == n-1


if __name__ == '__main__':
    check_angle_measures()
    for period in (7,36,39):
        check_squares(period)
    check_bessel_ratios()
    print("33 exact character moments and frequency lists passed")
    print("all simple rooted cycles through length four checked on three tori")
    print("240 exact positive Bessel coefficient differences passed")
