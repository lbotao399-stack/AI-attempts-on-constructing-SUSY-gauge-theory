"""Finite, exact SU(2) vertex check using twice-spin integer labels."""

from functools import lru_cache
from itertools import combinations_with_replacement


@lru_cache(maxsize=None)
def multiplicities(labels):
    if not labels:
        return {0: 1}
    result = {}
    for old, count in multiplicities(labels[:-1]).items():
        new = labels[-1]
        for total in range(abs(old - new), old + new + 1, 2):
            result[total] = result.get(total, 0) + count
    return result


def main():
    checks = 0
    for threshold in (4, 6, 8):
        for links in combinations_with_replacement(range(12), 6):
            if links[-1] <= threshold:
                continue
            capped = tuple(min(value, threshold + value % 2) for value in links)
            for fock in (0, 2, 4):
                before = multiplicities(links).get(fock, 0)
                after = multiplicities(capped).get(fock, 0)
                if before:
                    assert after, (links, threshold, fock)
                checks += 1
    print(f"{checks} exact capped SU(2) vertex tests passed.")


if __name__ == "__main__":
    main()
