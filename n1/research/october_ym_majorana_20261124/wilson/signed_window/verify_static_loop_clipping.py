"""Exact SU(2) spin labels are doubled integers."""

from collections import Counter
from itertools import product


def constituents(left, right):
    return set(range(abs(left-right), left+right+1, 2))


def verify(max_label=12):
    images = Counter()
    charged_cases = 0
    for old in product(range(max_label+1), repeat=4):
        h = min(old[0], old[3])
        new = tuple(j + 2 * (j <= h) for j in old)
        images[new] += 1
        for vertex in range(4):
            before = constituents(old[vertex-1], old[vertex])
            after = constituents(new[vertex-1], new[vertex])
            if vertex:
                assert before <= after
            else:
                external = set().union(*(constituents(k, 2) for k in before))
                assert external <= after
                charged_cases += len(external)
    assert max(images.values()) <= 16
    print(f"{sum(images.values())} loops, {charged_cases} charged channels, "
          f"maximum observed preimage multiplicity {max(images.values())}")


if __name__ == "__main__":
    verify()
