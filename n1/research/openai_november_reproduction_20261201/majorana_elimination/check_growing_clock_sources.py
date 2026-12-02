"""Finite checks for the two-column resolvent and the cubic error exponents."""

from fractions import Fraction
from itertools import product
import sympy as sp


def pairings(indices):
    if not indices:
        yield ()
        return
    i, *rest = indices
    for k, j in enumerate(rest):
        for others in pairings(rest[:k]+rest[k+1:]):
            yield ((i, j),) + others


def wick_powers():
    count = 0
    for marked in (set(), {1, 4}):
        leading = 7 if marked else 6
        for pairs in pairings(range(6)):
            for errors in product((0, 1), repeat=3):
                if not any(errors):
                    continue
                power = 0
                for (i, j), error in zip(pairs, errors):
                    if i//3 == j//3 and not error:
                        # Flat same-vertex contraction vanishes by color.
                        break
                    nmarks = int(i in marked) + int(j in marked)
                    power += int(nmarks == 2) if error and i//3 != j//3 else 0
                    if not error:
                        power += 3+nmarks
                else:
                    assert power >= (leading, 3, 0)[sum(errors)-1]
                    count += 1

    for decay, errors, inverse_radius, clock in (
            (9, (6, 3, 0), Fraction(1, 3), Fraction(1, 6)),
            (11, (7, 3, 0), Fraction(1, 4), Fraction(1, 8))):
        assert clock == inverse_radius/2  # delta = beta^(-1/2)
        assert min(k-inverse_radius*(decay-p)
                   for k, p in enumerate(errors, 1)) == 0
    return count


def resolvent():
    d = sp.Matrix([[3, 2, -1], [-1, 4, 1], [0, 1, 2]])
    assert d != d.T
    assert ((d+d.T)/2).is_positive_definite
    f = sp.Matrix([2, 1, -3])/7
    g = sp.Matrix([1, 0, 2])/5
    for x, y in product(sp.eye(3).columnspace(), repeat=2):
        r, l = y-d*f, x-d.T*g
        assert (x.T*d.inv()*y)[0] == (x.T*f+g.T*r+l.T*d.inv()*r)[0]


def tree_faces():
    # The endpoint of a positive bond has the same time-first ordered path once
    # the appended step has commuted past the later coordinate segments.
    checked = 0
    for z in product(range(-2, 3), repeat=4):
        for axis, step in product(range(4), (-1, 1)):
            word = [(i, 1 if k > 0 else -1) for i, k in enumerate(z)
                    for _ in range(abs(k))]
            pos = len(word)
            word.append((axis, step))
            while pos and word[pos-1][0] > axis:
                word[pos-1], word[pos] = word[pos], word[pos-1]
                pos -= 1
            swaps = len(word)-1-pos
            assert swaps <= sum(abs(k) for k in z[1:])
            if pos and word[pos-1] == (axis, -step):
                del word[pos-1:pos+1]
            end = tuple(v+step*(i == axis) for i, v in enumerate(z))
            assert word == [(i, 1 if k > 0 else -1) for i, k in enumerate(end)
                            for _ in range(abs(k))]
            checked += 1
    return checked


def clock_weights():
    weights = {Fraction(1, 2): 3, Fraction(1): 7, Fraction(3, 2): 2}
    for r in range(2, 12):
        moment = lambda d: sum(w*q**d for q, w in weights.items())
        assert moment(2*r)**2 <= moment(r)*moment(3*r)
        negative_including_zero = sum(w*q**r for q, w in weights.items() if q >= 1)
        assert negative_including_zero <= moment(3*r)


if __name__ == "__main__":
    resolvent()
    count = wick_powers()
    faces = tree_faces()
    clock_weights()
    print(f"PASS: exact two-sided resolvent, {count} nonzero Wick error cases, "
          f"{faces} ordered tree bonds, clock weights and both critical exponents")
