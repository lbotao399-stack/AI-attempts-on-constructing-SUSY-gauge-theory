"""Independent absolute-sign finite fixture for the increasing-order schedule.

This supplements, and does not modify, check_overlap_schedule_dec26.py
from PR #939. It fixes the ascending order of nilpotent source labels;
both even and odd marks are square-zero. Nothing here certifies an
analytic estimate, an interacting measure, or a milestone.
"""
from bisect import bisect_left
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from pathlib import Path

PIN = "622ade08b9a5405a1f8c9ebf5dc216ad551d5d27"
DONOR = Path(__file__).resolve().with_name("check_overlap_schedule_dec26.py")


def ordered_product(left, right, odd):
    """Sequentially insert the right word into the increasing left word."""
    labels = list(left)
    sign = 1
    for k in right:
        slot = bisect_left(labels, k)
        if slot < len(labels) and labels[slot] == k:
            return None, 0
        if k in odd:
            for passed in labels[slot:]:
                if passed in odd:
                    sign = -sign
        labels.insert(slot, k)
    return tuple(labels), sign


def encode(word):
    return sum(2**k for k in word)


def decode(mask, n):
    return tuple(k for k in range(n) if mask // 2**k % 2)


def expected(left, right, odd, x=F(1), y=F(1)):
    word, sign = ordered_product(left, right, odd)
    if sign:
        return {encode(word): sign*x*y}
    return {}


def load(data):
    ns = {"__name__": "_pinned_schedule_fixture", "__file__": str(DONOR)}
    exec(compile(data, str(DONOR), "exec"), ns)
    return ns


def audit(ns):
    # Explicit absolute sign (not merely an exchange or round-trip test).
    times, shuffle, series = (ns[k] for k in ("times", "shuffle", "series"))
    assert times({2: 1}, {1: 1}, 3) == {3: -1}
    assert times({1: 1}, {2: 1}, 3) == {3: 1}
    assert times({5: 1}, {10: 1}, 15) == {15: -1}
    assert times({10: 1}, {5: 1}, 15) == {15: -1}
    assert times({2: 1}, {1: 1}, 1) == {3: 1}

    # All ordered left/right words, all parity assignments, including
    # repeated labels and empty words, for up to five independent marks.
    pairs = shuffles = 0
    for n in range(1, 6):
        words = tuple(decode(mask, n) for mask in range(2**n))
        for odd in words:
            oddset = set(odd)
            oddmask = encode(odd)
            for left, right in product(words, repeat=2):
                row = expected(left, right, oddset, F(2, 3), F(-5, 7))
                a, b = encode(left), encode(right)
                got = times({a: F(2, 3)}, {b: F(-5, 7)}, oddmask)
                assert got == row, (n, odd, left, right, got, row)
                pairs += 1
                if row:
                    _, sign = ordered_product(left, right, oddset)
                    assert shuffle(a, b, oddmask) == sign
                    shuffles += 1

    # Crossing even monomials A=2 e0e2 + 3 e1e3, all labels odd.
    # A^2=-12 e0e1e2e3, A^3=0; fix exp and log coefficients
    # independently instead of deriving one from the other's output.
    a = {5: 2, 10: 3}
    assert times(a, a, 15) == {15: -12}
    assert series(a, 15, 4) == {0: 1, 5: 2, 10: 3, 15: -6}
    assert series({0: 1, 5: 2, 10: 3}, 15, 4, log=True) == {
        5: 2, 10: 3, 15: 6
    }
    assert series({0: 1, 5: 2, 10: 3, 15: -6}, 15, 4, log=True) == a
    return pairs, shuffles


def reject(ns, name):
    try:
        audit(ns)
    except AssertionError:
        print("MUTANT REJECTED:", name)
        return
    raise AssertionError("surviving mutant: " + name)


def main_bytes(data):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    digest = sha1(b"blob %d\0" % len(data) + data).hexdigest()
    assert digest == PIN, (digest, PIN)
    pairs, shuffles = audit(load(data))
    print(f"PASS {pairs} ordered products, {shuffles} disjoint shuffles, "
          "5 absolute fixtures and 4 crossing-even series fixtures")

    # In-memory only: retain the pinned module and code on disk untouched.
    reverse = load(data)
    original = reverse["shuffle"]
    reverse["shuffle"] = lambda left, right, odds: original(right, left, odds)
    reject(reverse, "reverse shuffle orientation")
    multiplier = b"shuffle(i, j, odds)*x*y"
    assert data.count(multiplier) == 1
    reject(load(data.replace(multiplier, b"x*y")), "omit multiplier in times")
    print("PASS both absolute-sign mutation controls")


if __name__ == "__main__":
    main_bytes(DONOR.read_bytes())
