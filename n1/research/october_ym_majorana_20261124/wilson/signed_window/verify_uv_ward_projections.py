"""Exact continuum Ward projections at unit time separation in units of pi^-4."""

from fractions import Fraction
from itertools import combinations, product


def spin_trace(word):
    """Normalized Euclidean Clifford trace using gamma_mu^2=1."""
    if any(word.count(axis) % 2 for axis in range(4)):
        return 0
    inversions = sum(left > right for i, left in enumerate(word) for right in word[i+1:])
    return (-1) ** inversions


def scalar_hessian(i, k):
    """Second derivative of pi^2 times the scalar propagator at e_0."""
    return Fraction(-2 * (i == k) + 8 * (i == 0) * (k == 0), 4)


def scalar_third(i, k, mu):
    pairs = (i == k) * (mu == 0) + (i == mu) * (k == 0) + (k == mu) * (i == 0)
    return 2 * pairs - 12 * (i == k == mu == 0)


def curvature(sink, source, derivative=None):
    i, j = sink
    k, l = source

    def kernel(first, second):
        if derivative is None:
            return scalar_hessian(first, second)
        return scalar_third(first, second, derivative)

    return (-(j == l) * kernel(i, k) + (j == k) * kernel(i, l)
            + (i == l) * kernel(j, k) - (i == k) * kernel(j, l))


def ward_projections():
    planes = tuple(combinations(range(4), 2))
    magnetic = tuple(combinations(range(1, 4), 2))
    answer = [[Fraction(0) for _ in range(3)] for _ in range(2)]
    for row, projection in enumerate([(), (0,)]):
        for sink, source in product(planes, magnetic):
            # Each contraction against the barred magnetic blade includes its minus sign.
            coefficient = -3 * curvature(sink, source) / Fraction(2)
            answer[row][2] += coefficient * spin_trace(projection + sink + (0,) + source)
            i, j = sink
            for mu in range(4):
                terms = [(-1, sink + (mu,), 0)]
                if mu == i:
                    terms.append((1, (j,), 1))
                if mu == j:
                    terms.append((-1, (i,), 1))
                for sign, gamma, column in terms:
                    pre = projection + gamma
                    derivative_curvature = curvature(sink, source, mu) * spin_trace(pre + (0,) + source)
                    derivative_gluino = curvature(sink, source) * (1 - 4 * (mu == 0)) * spin_trace(pre + (mu,) + source)
                    answer[row][column] -= Fraction(3, 2) * sign * (derivative_curvature + derivative_gluino)
    return answer


if __name__ == "__main__":
    matrix = ward_projections()
    assert matrix == [[0, -9, 0], [0, 0, Fraction(9, 2)]], matrix
    print("Point Ward matrix times pi^4:", [[str(entry) for entry in row] for row in matrix])
