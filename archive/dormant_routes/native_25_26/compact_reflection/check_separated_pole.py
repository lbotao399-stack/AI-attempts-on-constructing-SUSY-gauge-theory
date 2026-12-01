"""Finite cyclic inverse and zero-mean reflected Gram form, over the rationals."""

from fractions import Fraction as F


def verify_pole(size):
    green = [
        F(size*size-1, 12*size) - F(n*(size-n), 2*size)
        for n in range(size)
    ]
    assert sum(green) == 0
    for n in range(size):
        laplacian = 2*green[n] - green[n-1] - green[(n+1) % size]
        assert laplacian == int(n == 0) - F(1, size)

    # e_t-e_1 form an integer basis for real zero-sum positive-time tests.
    # Test every entry of their reflected Gram matrix.
    positive_times = range(2, size//2 + 1)
    for t in positive_times:
        for s in positive_times:
            reflection = green[t+s-1] - green[t] - green[s] + green[1]
            assert reflection == F((t-1)*(s-1), size)


if __name__ == "__main__":
    for lattice_size in (6, 12, 18, 24, 48):
        verify_pole(lattice_size)
        print(f"N={lattice_size}: cyclic Green inverse and every reflected Gram entry passed")
