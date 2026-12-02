"""Finite checks for the signed spatial-sheet comparison, using rational arithmetic."""

from collections import Counter
from fractions import Fraction as F
from itertools import product


def pairings(sites):
    if not sites:
        yield ()
        return
    for i in range(1,len(sites)):
        for rest in pairings(sites[1:i]+sites[i+1:]):
            yield ((sites[0],sites[i]),)+rest


def check_sheet_green():
    # Exact kernel of I + 2t - t(shift + backward shift) on a periodic line,
    # via its characteristic root r. Its diagonal is also the 4d spatial slice sum.
    for period,r in product((5,18,36),(F(1,2), F(4,5), F(7,8))):
        mass = (1-r)**2/r
        def kernel(j):
            d = j % period
            return (r**d+r**(period-d)) / ((1/r-r)*(1-r**period))
        for j in range(period):
            assert (mass+2)*kernel(j)-kernel(j-1)-kernel(j+1) == int(j == 0)
        assert sum(kernel(j) for j in range(period)) == 1/mass
        if period**2*mass >= 1:
            assert kernel(0)**2 * mass <= 4


def check_schur_compression():
    # Explicitly compress A tensor I between column/row vector embeddings.
    a = [[2,-1,5],[3,4,-2]]
    u = [[1,2],[-2,1]]
    v = [[3,-1],[0,2],[-1,-4]]
    for i,j in product(range(2),range(3)):
        expanded = sum(u[i][p]*a[i][j]*int(p == q)*v[j][q]
                       for p,q in product(range(2),repeat=2))
        assert expanded == a[i][j] * sum(b*c for b,c in zip(u[i],v[j]))


def check_wick_and_scaling():
    for (left,right),expected in (((1,1),{1:1}),((1,3),{1:3}),((3,3),{1:9,3:6})):
        counts = Counter(sum(i < left <= j for i,j in pairing)
                         for pairing in pairings(tuple(range(left+right))))
        assert counts == expected
    linear, cubic = F(1,2), F(1)
    row_powers = (2*linear,linear+cubic,2*cubic)
    assert row_powers == (1,F(3,2),2)
    assert min(row_powers)+min(row_powers[1:]) == F(5,2)


if __name__ == '__main__':
    check_sheet_green()
    check_schur_compression()
    check_wick_and_scaling()
    print('Periodic slice Green recurrence, Schur compression, and 1/3-leg Wick bounds passed.')
