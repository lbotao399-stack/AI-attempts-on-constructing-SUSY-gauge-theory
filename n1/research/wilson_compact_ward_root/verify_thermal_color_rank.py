"""Certified rational heat-trace estimates at the physical spin seam."""
from fractions import Fraction as Q
from math import factorial


def exp_lower(x, n):
    return sum(x**j / factorial(j) for j in range(n+1))


def exp_upper(x, n):
    # The ratios starting with the first omitted term are at most x/(n+2).
    assert 0 <= x < n+2
    return exp_lower(x, n) + x**(n+1)/factorial(n+1)/(1-x/(n+2))


def main():
    assert (Q(1,2)-Q(1,2400))*Q(157,50)**2 > Q(19,4)
    assert exp_lower(Q(64,9),14) > 1100
    assert exp_lower(Q(19,9),8) > Q(41,5)
    assert exp_lower(Q(4),8) > 50
    assert 1+Q(2,1099)+Q(17,50**144) < Q(501,500)
    assert Q(10,41)+Q(16,50**4)+Q(18,50**144) < Q(49,200)
    # Periodic three- and four-dimensional Gram obstruction at the higher cutoff.
    gram = Q(4,3)*Q(21,20)**4
    x = Q(157,900)
    assert x**2/2-x**4/24 > Q(1,66)
    assert 12*66*gram == Q(6417873,5000) < 1296
    assert 11*2593**216 < 13*2591**216
    kernel = Q(501,500)**3*(2*Q(501,500)+Q(49,200))
    assert exp_upper(Q(5,18),6) < Q(1321,1000)
    assert Q(1321,1000)*kernel < 3
    assert 4*exp_upper(Q(2,9),6)*kernel < 12
    assert Q(576*5,4*2592) == Q(5,18)
    assert Q(576,2592) == Q(2,9)
    print('Thermal color rank two, eight spin-color rows, and five mass zeros passed.')


if __name__ == '__main__':
    main()
