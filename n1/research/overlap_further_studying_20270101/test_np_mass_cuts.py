"""Synthetic finite-cut tests, with ordinary pairs and complex contact shears."""
from fractions import Fraction as Q
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mass_cuts import count, length_bound
from lift_ranks import interval


tau = Q(1, 128)
r = tau*tau
huge = 1/r**2
scaling = dict(threshold=tau, exponent=7, errors=(r**10, r, r**10))


def experiment(birth, length, complex_case):
    # At the two cuts use one ordinary outgoing direction e as well
    # as the cyclic target z (if present). Incoming ordinary boundary
    # w and an additional arrow ending on z after the appropriate cut.
    def read(b, c):
        alive = b >= birth
        end = c >= birth+2*length if length else False
        p = [[1, 0], [-1, 0]] if alive else [[1], [-1]]
        q = [[0, 0], [1, 0], [0, int(end)]]
        # One huge term on the outgoing input, another in the image of q.
        f = [[2*huge], [-huge], [huge]]
        if alive:
            f = [row+[x] for row, x in zip(f, (r, 3*huge, 1-r))]
        ip = [[0]*len(p[0]) for _ in p]
        iq = [[0, 0] for _ in q]
        imag = None
        if complex_case:
            imag = (ip, [[-x for x in row] for row in f], iq)
        got = count(p, f, q, imag=imag, **scaling)
        expected = 2 + int(end) + int(alive and not end)
        assert got == (expected, expected)
        return got
    for b in (birth-2, birth, birth+2):
        for k in range(1, 8):
            found = length_bound(read, b, k)
            expected = int((b, k) == (birth, length))
            assert found == (expected, expected)


def check():
    for k in range(8):
        experiment(10, k, False)
        experiment(10, k, True)
    assert interval([[1, 0], [huge, 1]], tau) == (1, 1)
    assert count([[1]], [[huge]], [[1]], **scaling) == (2, 2)
    assert count([], [[]], [[2]], **scaling) == (1, 1)
    assert count([[1]], [], [], **scaling) == (1, 1)
    assert count([], [[1, 0]], [[]], **scaling) == (1, 1)
    assert count([[]], [[]], [[]], **scaling) == (0, 0)
    assert count([], [[tau]], [[]], **scaling) == (0, 1)
    try:
        count([[0]], [[0, 1]], [[]], **scaling)
    except ValueError:
        pass
    else:
        raise AssertionError("different starting columns accepted")
    print("336 four-cut intervals, complex shears, small singular value and empty blocks passed")


if __name__ == "__main__":
    check()
