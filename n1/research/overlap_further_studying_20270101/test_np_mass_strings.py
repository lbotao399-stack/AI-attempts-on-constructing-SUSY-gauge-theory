"""Finite graded checks of mass-strings.md. No fit of a physical coefficient."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_np_chiral_contraction import mat, times, anti, add, minus


def example(j, xi, t):
    # z,z+,w ; y,y+,h.  The extra length-one string ending at w
    # is mixed into the mass action, while the differential is diagonal.
    x = xi*t
    grades = (0, 2, 0, 4*j+2, 4*j+4, 4)
    D = mat(6, 6, [(1, 3, x**j), (0, 4, x**(j+1)), (2, 5, t)])
    A = mat(6, 6, [(1, 0, 1), (0, 1, x), (2, 1, t),
                   (4, 3, 1), (5, 3, x**j), (3, 4, x)])
    H = mat(6, 6, [(5, 0, 1), (5, 2, -xi)])
    eye = mat(6, 6, [(i, i, x) for i in range(6)])
    assert not any(map(any, times(D, D)))
    assert times(D, A) == times(A, D)
    assert times(A, A) == add(eye, anti(D, H))
    for op, shift in [(D, 0), (A, 2), (H, 4)]:
        for row, col in product(range(6), repeat=2):
            if op[row][col]:
                gap = grades[col]+shift-grades[row]
                assert gap >= 0 and gap % 4 == 0
    z, y = [mat(6, 1, [(i, 0, 1)]) for i in (0, 3)]
    raw = times(A, y)
    correction = [[a[0]*x**j] for a in times(H, z)]
    expected = [[a[0]*x**(j+1)] for a in z]
    assert times(D, add(raw, minus(correction))) == expected
    assert (times(D, raw) != expected) == (t != 0)


def ranks():
    rng = Random(20270101)
    for _ in range(100):
        # zero length denotes an infinite string in this test.
        data = Counter((rng.randrange(12), rng.randrange(10)) for _ in range(19))
        cuts = Counter()
        for (b, length), count in data.items():
            positions = range(b, b+2*length if length else 42, 2)
            for target in positions:
                for source in range(b, target+1, 2):
                    cuts[source, target] += count
            if length:
                end = positions[-1]
                largest = b+4*length if length == 1 else b+2*length+2
                assert end+4 == largest
                parts = [len(positions[off::2]) for off in (0, 1)]
                assert parts == [(length+1)//2, length//2]
                assert sum(parts) == length
        recovered = Counter()
        for b in range(12):
            def born(c):
                return cuts[b, c]-cuts[b-2, c]
            for j in range(1, 11):
                recovered[b, j] = born(b+2*j-2)-born(b+2*j)
            recovered[b, 0] = born(b+28)
        assert recovered == data


def extension():
    # The first natural map ker f_{n+1/2} -> coker f_n
    # must be surjective. Check ranks on all one-dimensional patterns.
    for arrows in product((0, 1), repeat=9):
        ranks = (0,) + arrows + (0,)
        exact = all(1-ranks[k+1] == 1-ranks[k] for k in range(len(ranks)-1))
        assert exact == (not any(arrows))
    # Two singletons at successive weights can give a nonsplit column
    # if one only imposes the filtered square homotopy.
    # D y1=t z1, D y2=t z2, A y1=z2, grades 0,4,6,10.
    for t in range(1, 6):
        D = mat(4, 4, [(0, 1, t), (2, 3, t)])
        A = mat(4, 4, [(2, 1, 1)])
        H = mat(4, 4, [(1, 0, -1), (3, 2, -1)])
        assert times(A, D) == times(D, A)
        assert anti(D, H) == mat(4, 4, [(j, j, -t) for j in range(4)])
        # Only z1,y2 remain in K and d1 between them is zero.
        assert not any(map(any, times(A, A)))
        assert D[0][3] == 0


if __name__ == "__main__":
    for j, xi, t in product(range(1, 11), (1, -2, Fraction(2, 3)), (0, 1, 2, 5)):
        example(j, xi, t)
    ranks()
    extension()
    print("120 homotopy corrections, 100 rank diagrams and 512 extension patterns passed")
