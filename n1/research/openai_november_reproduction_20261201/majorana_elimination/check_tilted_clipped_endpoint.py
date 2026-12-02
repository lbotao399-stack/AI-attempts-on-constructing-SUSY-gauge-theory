"""Check determinant domination with noncommuting masks, physical kernels and paired multiplicity."""
from itertools import combinations
from math import prod
import sympy as sp


def check():
    g = sp.Rational(1, 16)
    zero_lift = sp.diag(g,0,0)
    v = sp.Matrix([1,2,1])
    rank_one = v*v.T/6
    tests = 0
    for values, mask in [((0,-2,3),zero_lift), ((0,-2,3),rank_one),
                         ((-g/2,1,2),rank_one), ((-3,2,1),rank_one),
                         ((0,0,3),sp.diag(g,g,0)), ((-1,1,3),sp.zeros(3))]:
        h = sp.diag(*values)
        regular = h+sp.I*mask
        # Each scalar here stands for a doubled physical eigenvalue.
        shifted = regular.H*regular-g*g*sp.eye(3)
        assert shifted.is_hermitian
        for size in range(1,4):
            for indices in combinations(range(3),size):
                assert shifted.extract(indices,indices).det().expand(complex=True) >= 0
        tilted_squared = sp.expand_complex(regular.det()*sp.conjugate(regular.det())).simplify()
        clipped = prod(max(g,abs(x)) for x in values)
        assert clipped**2 <= tilted_squared <= (clipped*(10/g)**mask.rank())**2
        if mask == zero_lift:
            assert clipped**2 == tilted_squared
        for size in range(4):
            for indices in combinations(range(3),size):
                block = regular.extract(indices,indices)
                original = prod(values[i] for i in indices)
                assert (block.det()*sp.conjugate(block.det())-original**2).simplify() >= 0
                assert (g**(3-size)*original)**2 <= tilted_squared
                tests += 1
    print(f'{tests} paired compression and complementary-product tests passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check()
