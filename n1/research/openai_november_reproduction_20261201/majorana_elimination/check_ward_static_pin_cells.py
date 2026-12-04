"""Exact Dirichlet lower bound in a spatial Wilson cell with one saturated site."""

from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

from sympy import Matrix, ones


def certify_cell():
    # Cube [-8,8]^3. Reflect signs and permute axes, preserving the center.
    h = 8
    pin = (0, 0, 0)
    sites = [v for v in combinations_with_replacement(range(h+1), 3) if v != pin]
    index = {v: i for i,v in enumerate(sites)}
    system = Matrix.zeros(len(sites))
    for i, v in enumerate(sites):
        for axis in range(3):
            for step in (-1,1):
                neighbor = list(v)
                neighbor[axis] += step
                if abs(neighbor[axis]) > h:
                    continue
                key = tuple(sorted(map(abs,neighbor)))
                system[i,i] += 1
                if key != pin:
                    system[i,index[key]] -= 1
    # The system is twice the Wilson half-Laplacian, hence the right side 2.
    rhs = 2*ones(len(sites),1)
    num, den = system.to_DM().solve_den(rhs.to_DM(),method='rref')
    numerator = num.to_Matrix()
    denominator = num.domain.to_sympy(den)
    assert system*numerator == rhs*denominator
    values = {v:numerator[i]/denominator for v,i in index.items()}
    assert len(values)==164 and min(values.values()) > 0
    assert 2389 < max(values.values()) < 2390
    values[pin] = 0
    for v,z in values.items():
        for axis,coord in enumerate(v):
            if coord == h:
                continue
            neighbor = list(v)
            neighbor[axis] += 1
            assert values[tuple(sorted(neighbor))] >= z
    assert F(1,2390)-F(1,2592) == F(101,3097440)

    assert F(1)-F(2390,2592) == F(101,1296)
    assert 5 + F(1,2592) + F(3888,101) < 44
    assert sum(F(comb(6,j),64*(1+j)) for j in range(7)) == F(127,448)
    assert F(2592,2591)*F(127,448) < F(2,7)
    assert 44*F(2,7) < 13
    assert 12*48*3**3 == 15552 and 12*48**4 == 63700992


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    certify_cell()
    print('164 rational cell equations, all outward differences, and the gap passed.')
