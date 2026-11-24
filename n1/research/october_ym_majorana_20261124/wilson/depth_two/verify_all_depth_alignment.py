"""Exact multi-level geometry and rank-bound constants."""

from fractions import Fraction
from itertools import product


def main():
    for depth in range(1, 10):
        steps = 8 * sum(3**level for level in range(depth))
        replacements = 8 * sum(sum(3**k for k in range(level))
                               for level in range(1, depth))
        assert steps == 4*(3**depth-1)
        assert replacements == 2*3**depth-4*depth-2
    # In a periodic side-six plane every fine face is charged once by
    # its containing straight coarse 3x3 array.
    seen = set()
    for i, j in product(range(2), repeat=2):
        for a, b in product(range(3), repeat=2):
            face = (3*i+a, 3*j+b)
            assert face not in seen
            seen.add(face)
    assert len(seen) == 36
    assert Fraction(4, 81-1) == Fraction(1,20)
    assert 18+24*112 == 2706
    assert 24*4 == 96
    assert 16+448*96 == 43024
    assert 8*(896+4*43024) == 1383936
    assert 3*2706 == 8118
    print('PASS: nine nested length and substitution counts, exact 3x3 '
          'face incidence and all entropy/recursion/density constants.')


if __name__ == '__main__':
    main()
