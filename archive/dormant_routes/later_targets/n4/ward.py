"""Exact oriented-link check of the undeformed A4* scalar supersymmetry."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations


ORIGIN = (0, 0, 0, 0)
STEPS = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (-1, -1, -1, -1))


def move(site, *directions):
    return tuple(x + sum(STEPS[i][axis] for i in directions) for axis, x in enumerate(site))


@dataclass(frozen=True)
class Field:
    name: str
    directions: tuple
    site: tuple

    def endpoints(self):
        offset = move(self.site, *self.directions)
        if self.name in ("chi", "Ubar"):
            return offset, self.site
        return self.site, offset


def ubar(direction, site):
    return Field("Ubar", (direction,), site)


def chi(i, j, site):
    assert i < j
    return Field("chi", (i, j), site)


def q_field(field):
    if field.name == "U":
        return [(1, (Field("psi", field.directions, field.site),))]
    if field.name == "eta":
        return [(1, (Field("d", (), field.site),))]
    if field.name == "chi":
        i, j = field.directions
        n = field.site
        # Catterall--Giedt (3), Q chi = -Fbar.
        return [(1, (ubar(j, move(n, i)), ubar(i, n))),
                (-1, (ubar(i, move(n, j)), ubar(j, n)))]
    assert field.name in ("Ubar", "psi", "d")
    return []


def q_word(word):
    sign = 1
    for index, field in enumerate(word):
        for coefficient, replacement in q_field(field):
            yield sign * coefficient, word[:index] + replacement + word[index+1:]
        if field.name in ("chi", "psi", "eta"):
            sign = -sign


def endpoints(word):
    ends = [field.endpoints() for field in word]
    assert all(left[1] == right[0] for left, right in zip(ends, ends[1:]))
    return ends[0][0], ends[-1][1]


def check_nilpotence():
    fields = [Field(name, (i,), ORIGIN) for name in ("U", "psi", "Ubar") for i in range(5)]
    fields.extend(chi(i, j, ORIGIN) for i, j in combinations(range(5), 2))
    fields.extend(Field(name, (), ORIGIN) for name in ("eta", "d"))
    for field in fields:
        result = Counter()
        for first, word in q_field(field):
            assert endpoints(word) == field.endpoints()
            for second, twice_varied in q_word(word):
                result[twice_varied] += first * second
        assert not any(result.values())
    return len(fields)


def check_bianchi():
    for i, j, k in combinations(range(5), 3):
        result = Counter()
        for u, v, w in ((i, j, k), (j, k, i), (k, i, j)):
            sign = 1 if u < v else -1
            low, high = sorted((u, v))
            for coefficient, curvature in q_field(chi(low, high, move(ORIGIN, w))):
                result[curvature + (ubar(w, ORIGIN),)] += sign * coefficient
            for coefficient, curvature in q_field(chi(low, high, ORIGIN)):
                result[(ubar(w, move(ORIGIN, u, v)),) + curvature] -= sign * coefficient
        assert len(result) == 6
        assert all(endpoints(word) == (move(ORIGIN, i, j, k), ORIGIN) for word in result)
        assert not any(result.values())


def trace_key(word):
    # After one Q variation there is one chi. Moving it to the front crosses
    # only even fields. A common translation represents the periodic site sum.
    assert sum(field.name == "chi" for field in word) == 1
    offset = next(i for i, field in enumerate(word) if field.name == "chi")
    cyclic = word[offset:] + word[:offset]
    origin = cyclic[0].site
    return tuple(Field(f.name, f.directions, tuple(x-y for x, y in zip(f.site, origin)))
                 for f in cyclic)


def check_closed_action():
    result = Counter()
    paths = variations = 0
    for indices in permutations(range(5)):
        i, j, k, l, m = indices
        inversions = sum(x > y for x, y in combinations(indices, 2))
        sign = (-1)**(inversions + (i > j) + (l > m))
        low, high = sorted((i, j))
        tail = chi(*sorted((l, m)), move(ORIGIN, i, j, k))
        terms = [
            (sign, (tail, chi(low, high, move(ORIGIN, k)), ubar(k, ORIGIN))),
            (-sign, (tail, ubar(k, move(ORIGIN, i, j)), chi(low, high, ORIGIN))),
        ]
        for coefficient, word in terms:
            assert endpoints(word) == (ORIGIN, ORIGIN)
            paths += 1
            for graded_sign, varied in q_word(word):
                assert endpoints(varied) == (ORIGIN, ORIGIN)
                result[trace_key(varied)] += coefficient * graded_sign
                variations += 1
    assert (paths, variations) == (240, 960) and len(result) > 0
    assert not any(result.values())
    return paths, variations


def main():
    assert move(ORIGIN, *range(5)) == ORIGIN
    print("Q^2 = 0 on", check_nilpotence(), "independent field types and orientations")
    check_bianchi()
    print("Bianchi identity: six independent link words cancel on each of ten triples")
    paths, variations = check_closed_action()
    print(f"Q S_closed = 0: {paths} closed paths, {variations} signed variation terms")


if __name__ == "__main__":
    main()
