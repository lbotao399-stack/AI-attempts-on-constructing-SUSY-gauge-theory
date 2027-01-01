"""Edge integrals of homogeneous polynomials and the derivative budget."""
from fractions import Fraction as F
from math import comb, prod
from random import Random
from itertools import product

rng = Random(1911)
pairs = ((0, 0, 0, 0), (-1, -2, -3, -4), (4, 3, 1, 2), (0, -3, 5, 0))


def shift(x, i, step=1):
    return tuple(v+step*(k == i) for k, v in enumerate(x))


def mon(x, a):
    return prod(v**p for v, p in zip(x, a))


def integ(x, a, i):
    m = a[i]+1
    return F((x[i]+1)**m-x[i]**m, m)*prod(
        v**p for k, (v, p) in enumerate(zip(x, a)) if k != i)


def inverse(m):
    # coefficients of p such that integral from x to x+1 is x^m
    p = [F(0)]*(m+1)
    for j in reversed(range(m+1)):
        p[j] = F(j == m)-sum(F(comb(k, j), k+1-j)*p[k] for k in range(j+1, m+1))
    return p


cases = 0
for degree in range(9):
    for repeat in range(63):
        a = (0, 0, 0, 0)
        for _ in range(degree):
            a = shift(a, rng.randrange(4))
        mu = rng.randrange(4)
        x = pairs[repeat % len(pairs)]
        # One input basis edge x^a, in direction mu
        trial = [F(0)]*4
        for j, coeff in enumerate(inverse(a[mu])):
            b = shift(a, mu, j-a[mu])
            power = sum(b)
            for i in range(4):
                # radial gauge for a one-form p with only component mu
                radial = F(0)
                if i == mu:
                    radial += power*integ(x, b, i)
                if b[i]:
                    radial -= b[i]*integ(x, shift(shift(b, i, -1), mu), i)
                # chi(x) = x^mu p_mu(x)/(power+1)
                dchi = mon(shift(x, i), shift(b, mu))-mon(x, shift(b, mu))
                trial[i] += coeff*(radial+F(dchi))/(power+1)
                if not power:
                    assert not radial
        assert trial == [mon(x, a)*(i == mu) for i in range(4)]
        cases += 1


def newton(z, k):
    return F(prod(z-j for j in range(k)), prod(range(1, k+1)))


for z in range(-31, 26):
    for d in range(9):
        assert z**d == sum(newton(z, j)*sum(
            (-1)**(j-l)*comb(j, l)*l**d for l in range(j+1)) for j in range(d+1))


checks = 0
for D in range(5, 29):
    P = D-2
    R = D+1
    for k in range(2*(D+1)//3+1):
        twice_w = 2*(D+1)-(k % 2)
        potential = 2*(1+P)+3*k+4*(k == 0)
        assert potential >= twice_w
        if k:
            end = 2*P+3*k+4*(k == 1)
            assert end >= twice_w
        for i in range(R+1):
            # A highest differential contains i directions and R-i radial inputs.
            for z, noise in product((F(1, 4), F(1, 16)), (F(1, 8), F(1, 32))):
                assert z**i*(z+noise)**(R-i) <= 2**R*(z**R+noise**R)
            checks += 1
for i in range(2, 7):
    weights = [sum(p) for p in product((2, 3, 4), repeat=i) if p != (2, 2)]
    assert min(weights) >= 5
print(f"Passed {cases} radial decompositions, signed Newton shifts and {checks} order checks")
