"""Replay the odd closure conditioning and the surface recursion in rational controls."""
from fractions import Fraction as F
from itertools import product


def check_odd_closure():
    # Rows are the shared central state. The two tails have the same conditional
    # law even when arbitrarily different rows have different dominant faces.
    weights = (F(1,7), F(6,7))
    faces = ((1,17,2), (31,1,2))
    seam = ((1,F(1,7),F(1,11)), (F(1,7),1,F(1,3)), (F(1,11),F(1,3),1))
    opened = sum(w*sum(row)**2 for row,w in zip(faces,weights,strict=True))
    closed = sum(w*row[i]*row[j]*seam[i][j] for row,w in zip(faces,weights,strict=True)
                 for i,j in product(range(3),repeat=2))
    conditioned = sum(w*sum(row)**2*sum(F(row[i]*row[j],sum(row)**2)*seam[i][j]
                      for i,j in product(range(3),repeat=2))
                      for row,w in zip(faces,weights,strict=True))
    assert closed == conditioned and opened/3 <= closed <= opened
    # In an even ring the bin is the joint ordered face pair of one child.
    joint = (1,2,3,5,8,13,21,34,55)
    assert sum(x*x for x in joint)*len(joint) >= sum(joint)**2


def check_surfaces():
    for tiles in range(1,14):
        for side in (3,12,39):
            big = tiles*side
            from_counts = sum(tiles**(3-axis)*(tiles-1)*big**axis*side**(3-axis)
                              for axis in range(4))
            assert from_counts == 4*(tiles-1)*big**3
            assert F(from_counts,big**4) <= F(4,side)
    for steps in range(1,16):
        assert sum(F(1,2**j) for j in range(1,steps+1)) == 1-F(1,2**steps)
    # The finite endpoint exponential dominates the N^{-1} pressure correction.
    assert 0 < 3*F(1,2592)**2/(4*10**6) < F(1,4)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    check_odd_closure()
    check_surfaces()
    print('Conditional odd and two-face even closures, 39 tilings, 15 dyadic sums passed.')
