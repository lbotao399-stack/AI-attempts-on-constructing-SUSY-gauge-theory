"""Integer replay of the SU(2) invariant capping step."""

from collections import Counter
from itertools import combinations_with_replacement
from random import Random


def multiplicities(labels):
    result = Counter({0: 1})
    for label in labels:
        combined = Counter()
        for old, multiplicity in result.items():
            for new in range(abs(old - label), old + label + 1, 2):
                combined[new] += multiplicity
        result = combined
    return result


def cap(label, limit):
    if label <= limit:
        return label
    return limit - (label - limit) % 2


def verify_one(labels, outside_maximum, limit):
    before = multiplicities(labels)
    capped = tuple(cap(label, limit) for label in labels)
    after = multiplicities(capped)
    for exterior, dimension in before.items():
        if exterior <= outside_maximum:
            assert after[exterior] >= 1, (labels, capped, exterior)
            assert dimension <= after[exterior] * product(label + 1 for label in labels)


def product(values):
    out = 1
    for value in values:
        out *= value
    return out


def main():
    tested = 0
    rng = Random(20261128)
    for exterior_max in (0, 2, 5, 12):
        limit = exterior_max + 1
        for label in range(256):
            assert cap(label, limit) <= label
            assert cap(label, limit) % 2 == label % 2
            assert abs(cap(label+1, limit)-cap(label, limit)) == 1
        for degree in range(1, 7):
            for labels in combinations_with_replacement(range(9), degree):
                verify_one(labels, exterior_max, limit)
                tested += 1
            for _ in range(200):
                labels = tuple(rng.randrange(64) for _ in range(degree))
                verify_one(labels, exterior_max, limit)
                tested += 1
    print(f"Exact SU(2) fusion capping verified on {tested} incident spin lists.")


if __name__ == '__main__':
    main()
