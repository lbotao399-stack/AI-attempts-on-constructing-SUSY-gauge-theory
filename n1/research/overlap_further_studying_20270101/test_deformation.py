"""Exact test of the reverse construction in deformation.md, including pairs."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product


class Matrix(dict):
    def __add__(self, other):
        z = defaultdict(F, self)
        for key, c in other.items():
            z[key] += c
        return Matrix({key: c for key, c in z.items() if c})

    def __sub__(self, other):
        return self + (-1) * other

    def __rmul__(self, c):
        return Matrix({k: c * v for k, v in self.items() if c * v})

    def __matmul__(self, other):
        z = defaultdict(F)
        for ((i, j), a), ((k, l), b) in product(self.items(), other.items()):
            if j == k:
                z[i, l] += a * b
        return Matrix({key: c for key, c in z.items() if c})


def arrows(*pairs):
    return Matrix({(y, x): F(1) for x, y in pairs})


def projector(names):
    return arrows(*[(k, k) for k in names])


def reverse(z):
    return Matrix({(y, x): F(1) / c for (x, y), c in z.items()})


def check(h, xi, c):
    grades = {
        "1": (0, 0),
        "S": (2, 2),
        "a": (4, 3),
        "SS": (4, 4),
        "Sa": (6, 5),
        "SSS": (6, 6),
        "x": (6, 2),
        "w": (8, 3),
        "b": (8, 4),
        "p": (10, 5),
        "A": (8, 1),
        "SA": (10, 3),
        "C": (10, 2),
        "SC": (12, 4),
        "U": (14, 5),
        "SU": (16, 7),
        "i": (3, 1),
        "j": (3, 2),
        "k": (7, 3),
        "l": (7, 4),
    }
    I = projector(grades)
    d = arrows(("a", "SS"), ("Sa", "SSS"), ("w", "b"), ("i", "j"), ("k", "l"))
    s = reverse(d)
    P = I - d @ s - s @ d
    assert P @ P == P and not (s @ P or P @ s or s @ s)
    L = arrows(
        ("1", "S"),
        ("S", "SS"),
        ("SS", "SSS"),
        ("a", "Sa"),
        ("x", "b"),
        ("A", "SA"),
        ("C", "SC"),
        ("U", "SU"),
    ) - h * arrows(("w", "p"))
    H = arrows(("1", "a"), ("S", "Sa"), ("A", "SC"), ("i", "l"))
    assert not d @ d and d @ L == L @ d and d @ H + H @ d == L @ L and L @ H == H @ L and not H @ H

    S = P @ L @ P
    T = P @ (H - L @ s @ L) @ P
    J = reverse(S)
    K = P - S @ J - J @ S
    assert K == projector(["x", "p"]) and S @ T == T @ S
    tau = K @ T @ K
    assert tau == h * arrows(("x", "p"))
    r = reverse(tau)
    assert tau @ r + r @ tau == K and not r @ r
    W = T - tau
    A = J @ W + K @ W @ J
    assert A and S @ A + A @ S == W
    B = s @ L + P @ L @ s
    e = c * arrows(("U", "C"), ("SU", "SC"))
    assert not e @ e and S @ e == e @ S and J @ e == e @ J

    def build(t):
        Q = d + t * (e - xi * r)
        M = S + (t * xi) * J
        N = tau - (t * xi) * s
        for b in (A, B):
            R = Q @ b + b @ Q
            N = N + M @ b + b @ M + b @ R
            M = M + R
        return Q, M, N

    q0, m0, n0 = build(0)
    assert q0 == d and m0 == L
    delta = H - n0
    assert delta and not P @ delta @ P
    G = s @ delta - P @ delta @ s
    assert d @ G - G @ d == delta
    # Affine operators give identities of degree at most two.
    for t in map(F, [0, 1, -2]):
        Q, M, N = build(t)
        N = N + Q @ G - G @ Q
        assert not Q @ Q and Q @ M == M @ Q and Q @ N + N @ Q == M @ M - (t * xi) * I
        if t == 0:
            assert (Q, M, N) == (d, L, H)
        else:
            assert Q["x", "p"] == -t * xi / h
            assert Q.get(("C", "U"), 0) == Q.get(("SC", "SU"), 0) == t * c
        for op, base, (a, b) in zip((Q, M, N), (d, L, H), [(0, 1), (2, 2), (4, 3)]):
            for j, z in enumerate([base, op - base]):
                for y, x in z:
                    assert tuple(v - u for u, v in zip(grades[x], grades[y])) == (
                        a - 4 * j,
                        b - 4 * j,
                    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for c in (0, F(-7, 3)):
        check(F(2, 3), F(5, 11), c)
    print(
        "20 states, secondary via contractible pair, both homotopy changes and both free ranks PASS"
    )
