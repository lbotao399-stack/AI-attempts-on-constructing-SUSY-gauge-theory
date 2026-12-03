"""Exact center action on a clover at the original probe vertex."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def moved(links, face):
    return -1 if len(links.intersection(face)) % 2 else 1


def check_masks():
    radial = set(product(range(4), (-1, 1)))
    faces = [frozenset((a, b)) for a, b in combinations(sorted(radial), 2)
             if a[0] != b[0]]
    assert len(faces) == 24
    four = [set()] + [{a for a in radial if a[0] in (0, j)} for j in (1, 2, 3)]
    for x, y in combinations(four, 2):
        difference = x.symmetric_difference(y)
        assert difference in four or radial-difference in four
        assert sum(moved(difference, f) < 0 for f in faces) == 16
    assert all(sum(moved(x, f) for x in four) == 0 for f in faces)

    masks = [{(i, -1), (i, 1), (j, sign)}
             for i, j in permutations(range(4), 2) for sign in (-1, 1)]
    for mask in masks:
        assert sum(moved(mask, f) < 0 for f in faces) == 14
    for face in faces:
        assert sum(moved(mask, face) for mask in masks) == -4

    counts = Counter()
    for size in range(9):
        for chosen in combinations(radial, size):
            counts[sum(moved(set(chosen), f) for f in faces)] += 1
    assert counts == {-8: 6, -4: 96, 0: 88, 4: 48, 12: 16, 24: 2}


def check_readout():
    orbit = [z for z in product((-1, 1), repeat=3) if z[0]*z[1]*z[2] == 1]
    cases = 0
    for tangents in product((Fraction(-3, 5), Fraction(0), Fraction(1, 3)), repeat=3):
        def weight(z):
            val = 1
            for sign, tangent in zip(z, tangents):
                val *= 1+sign*tangent
            return val
        total = sum(weight(z) for z in orbit)
        for i in range(3):
            j, k = (i+1) % 3, (i+2) % 3
            mean = sum(weight(z)*z[i] for z in orbit)/total
            assert mean == ((tangents[i]+tangents[j]*tangents[k]) /
                            (1+tangents[i]*tangents[j]*tangents[k]))
        cases += 1

    def bias(weights):
        return Fraction(max(weights)-min(weights), max(weights)+min(weights))
    for weights, other in product(((1, 1, 1, 1), (1, 2, 8, 4), (5, 4, 7, 9)), repeat=2):
        for i, j in product(range(3), repeat=2):
            terms = [weights[r]*other[s]*(z[i]*w[j]-2*z[j]*w[(i+1) % 3])
                     for r, z in enumerate(orbit) for s, w in enumerate(orbit)]
            assert abs(sum(terms)) <= bias(weights)*bias(other)*sum(map(abs, terms))
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_masks()
    cases = check_readout()
    print(f"All 256 radial masks, 24 three-bond flips, "
          f"and {cases} conditional readout and two-history checks passed.")
