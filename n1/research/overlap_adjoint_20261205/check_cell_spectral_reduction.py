"""Exact ranks of the auxiliary cell cutoff on admitted SU(2) gauge fixtures."""
from fractions import Fraction
from itertools import product


def inspected_plane_faces():
    # A positive 1-2 face is inspected if one of its four vertices lies
    # within four steps of the origin. The N>=96 torus does not identify any.
    return {tuple(site[i] - (corner[i] if i < 2 else 0) for i in range(4))
            for site in product(range(-4, 5), repeat=4) if sum(map(abs, site)) <= 4
            for corner in product(range(2), repeat=2)}


def below_root(value, square):
    return value < 0 or value**2 < square


def check_rank(t, expected):
    # U_2(x)=g^(x_1 mod 2), all other links identity. The positive
    # 1-2 faces are g or g^-1 with identical adjoint chord.
    trace = 2 * (1 - t*t) / (1 + t*t)
    fundamental_chord_squared = 2 - trace
    chord = 4 * t / (1 + t*t)
    assert fundamental_chord_squared < Fraction(1, 240)**2
    assert chord**2 == 4 - trace**2
    s = Fraction(1, 9)
    potential_squared = s**2 + 900 * len(inspected_plane_faces()) * chord**2
    # On the 3^4 Neumann cell only the positive/negative direction-2 hops
    # change. Their two half-hops give a norm difference at most chord.
    # The actual cutoff L_C < M + 2s is bracketed by the following free counts.
    eigenvalues = [sum(frequencies) for frequencies in
                   product([0, Fraction(1, 2), Fraction(3, 2)], repeat=4)]
    lower = 12 * sum(below_root(v + chord - 2*s, potential_squared) for v in eigenvalues)
    upper = 12 * sum(below_root(v - chord - 2*s, potential_squared) for v in eigenvalues)
    assert lower == upper == expected
    print(f"t={t}: {lower} active spin-colour rows")


if __name__ == "__main__":
    assert len(inspected_plane_faces()) == 620
    for parameter, expected in [(0, 12), (Fraction(1, 10000), 60),
                                (Fraction(1, 6000), 60), (Fraction(1, 3000), 132),
                                (Fraction(1, 2000), 228)]:
        check_rank(Fraction(parameter), expected)
