"""Exact noncommuting transfers for the physical slice-to-kinetic matter mark."""

from fractions import Fraction as F
from itertools import product


def transpose(matrix):
    return tuple(zip(*matrix))


def times(left, right):
    return tuple(tuple(sum(a*b for a, b in zip(row, column)) for column in transpose(right))
                 for row in left)


def chain(*matrices):
    result = matrices[0]
    for matrix in matrices[1:]:
        result = times(result, matrix)
    return result


def trace(matrix):
    return sum(matrix[i][i] for i in range(len(matrix)))


def power(matrix, count):
    value = ((1, 0), (0, 1))
    for _ in range(count):
        value = times(value, matrix)
    return value


def check():
    rotation = ((F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))
    a = chain(rotation, ((2, 0), (0, 1)), transpose(rotation))
    inverse = chain(rotation, ((F(1, 2), 0), (0, 1)), transpose(rotation))
    k = ((F(1, 4), 0), (0, F(4, 9)))
    projector = ((1, 0), (0, 0))
    t = chain(a, k, a)
    mark = chain(inverse, projector, a)
    physical_mark = chain(a, k, projector, a)
    assert physical_mark == times(t, mark) and physical_mark != times(mark, t)
    # F=A², q=4.  The fully deformed trace is the scalar-Fock partition.
    deformation = chain(((4, 0), (0, 4)), inverse, inverse)
    for period in (12, 18, 24):
        assert trace(power(times(t, deformation), period)) == trace(power(times(((4, 0), (0, 4)), k), period))

    period = 18
    sources = (((1, 2), (-1, 3)), ((2, -1), (1, -2)))
    cases = 0
    for separation in (5, 6, 7):
        b = period-separation-2
        for left in {(b-1)//2, b//2}:
            right = b-left-1
            s_left = period-2-2*(left+1)
            s_right = period-2-2*right
            assert s_left+s_right == 2*separation
            for v, w in product(sources, repeat=2):
                exact = trace(chain(power(t, separation-2), v, power(t, left), physical_mark,
                                    power(t, right), transpose(w)))

                def spatial_column(sep, source):
                    assert not (period-sep-2) % 2 and not (sep-2) % 2
                    return chain(power(t, (period-sep-2)//2), transpose(source),
                                 power(t, (sep-2)//2))

                restored = trace(chain(transpose(spatial_column(s_left, v)), mark,
                                       spatial_column(s_right, w)))
                assert restored == exact
                cases += 1
    for p1, p2 in product((F(0), F(1, 5), F(1, 2), F(4, 5), F(1)), repeat=2):
        h1, h2 = 3*p1*(1-p1), 3*p2*(1-p2)
        weights = ((1-h1)*(1-h2)+h1*h2/9,
                   h1*(1-h2)+(1-h1)*h2+h1*h2/3, 5*h1*h2/9)
        assert sum(weights) == 1 and all(v >= 0 for v in weights)
        assert 2*weights[1]+6*weights[2] == 2*(h1+h2)
    return cases


if __name__ == "__main__":
    print("Exact potential/kinetic mark pairings:", check())
