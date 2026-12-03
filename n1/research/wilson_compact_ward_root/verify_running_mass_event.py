"""Exact finite checks for the rooted-trial and exterior-power estimates."""
from itertools import combinations
from sympy import Matrix, Rational, eye, zeros


def trace_trial():
    # The columns of B have different lengths. Skew hopping makes L and W
    # fail to commute, as they can on a curved gauge field.
    bond = Matrix([[1, 0], [0, 2], [1, 1]])
    wilson = bond.T * bond
    mass = Rational(1, 3)
    massless = wilson + Matrix([[0, 2], [-2, 0]])
    plus = massless + mass * eye(2)
    minus = massless - mass * eye(2)
    gram = plus.T * plus
    assert gram * wilson != wilson * gram
    assert gram - minus.T * minus == 4 * mass * wilson
    optimum = gram.inv() * bond.T
    for trial in (optimum, zeros(2, 3), Matrix([[2, 0, -1], [0, 3, 1]])):
        image = plus * trial
        lower = 2 * (bond * trial).trace() - (image.T * image).trace()
        difference = optimum - trial
        square = difference.T * gram * difference
        assert (gram.inv() * wilson).trace() - lower == square.trace() >= 0


def color_trace():
    rotations = [
        Matrix([[0, -1, 0], [1, 0, 0], [0, 0, 1]]),
        Matrix([[1, 0, 0], [0, Rational(3, 5), -Rational(4, 5)],
                [0, Rational(4, 5), Rational(3, 5)]]),
    ]
    assert rotations[0] * rotations[1] != rotations[1] * rotations[0]
    for rotation in (*rotations, rotations[0] * rotations[1]):
        assert rotation.T * rotation == eye(3) and rotation.det() == 1
        for hop in (rotation, rotation.T):
            chord = hop - eye(3)
            assert 2 * chord.trace() == -(chord.T * chord).trace()


def deleted_pairs():
    # Eigenvalues of 4 delta X, counted with pairs in this diagonal fixture.
    # Removing an entire pair tests the extremal loss 2j, including zeros of D_-.
    for spectrum in ((0, 1, 1), (Rational(1, 5), Rational(3, 4), 1)):
        expanded = sorted(spectrum * 2)
        for j in range(len(spectrum) + 1):
            keep = len(expanded) - 2 * j
            sums = [sum(s) for s in combinations(expanded, keep)]
            assert min(sums) == sum(expanded[:keep])
            assert sum(expanded) - min(sums) <= 2 * j
    assert Rational(5, 2) - 1 == Rational(3, 2)


if __name__ == '__main__':
    trace_trial()
    color_trace()
    deleted_pairs()
    print('Noncommuting trace trial, rooted color trace and deleted-pair bounds passed.')
