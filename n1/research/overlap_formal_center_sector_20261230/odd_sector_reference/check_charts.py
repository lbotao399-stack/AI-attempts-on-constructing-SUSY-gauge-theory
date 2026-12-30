"""Finite sign replay for the cover and centered parents in charts.md."""
from itertools import combinations, product
import json
from pathlib import Path


PLANES = tuple(combinations(range(4), 2))
VECTORS = tuple(product(range(2), repeat=4))
AXES = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))


def add(x, y):
    return tuple(i + j for i, j in zip(x, y))


def check_flux(bits):
    """Exhaust the vertex parities and both increments of each face."""
    def exponent(v, c):
        return sum(b * v[i] * c[j] for b, (i, j) in zip(bits, PLANES)) % 2

    count = 0
    for q in VECTORS:
        for a in VECTORS:
            for d in AXES:
                # Non-crossing edges have zero increment and trivial identity.
                assert (exponent(add(q, a), d) + exponent(q, d)
                        + exponent(a, q) + exponent(a, add(q, d))) % 2 == 0
                count += 1
            for c in VECTORS:
                # The discrepancy in composing shifts is independent of q.
                assert (exponent(a, add(q, c)) + exponent(c, q)
                        + exponent(a, c) + exponent(add(a, c), q)) % 2 == 0
                count += 1
        for bit, (i, j) in zip(bits, PLANES):
            for u, t in product(range(2), repeat=2):
                d = tuple(u * r for r in AXES[i])
                e = tuple(t * r for r in AXES[j])
                assert (exponent(q, d) + exponent(add(q, d), e)
                        + exponent(add(q, e), d) + exponent(q, e)) % 2 == bit * u * t
                count += 1
    return count


def check_parents():
    """Check representative integer scales over four periods, one axis at a time."""
    n0 = 96
    count = 0
    for n in (96, 288, 864):
        for ratio in (3, 9, 27):
            alpha = (n // n0 - 1) // 2
            fine_alpha = (n * ratio // n0 - 1) // 2
            for v in range(-2 * n * ratio, 2 * n * ratio):
                parent = (v + (ratio - 1) // 2) // ratio
                assert (v + fine_alpha) // (n * ratio) == (parent + alpha) // n
                count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("The replay requires enabled assertions")
    document = Path(__file__).with_name("charts.md").read_text(encoding="utf-8")
    assert document.endswith("\n") and document.count("$$") % 2 == document.count("$") % 2 == 0
    assert all(line.rstrip() == line for line in document.splitlines())
    odd = [b for b in product(range(2), repeat=6)
           if (b[0] * b[5] + b[1] * b[4] + b[2] * b[3]) % 2]
    count = sum(check_flux(b) for b in odd) + check_parents()
    assert len(odd) == 28 and count == 348800
    print(json.dumps({"odd_classes": len(odd), "identities": count},
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
