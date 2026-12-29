"""Ordered jets on incidence sets, with unrestricted complementary evaluations."""
from itertools import product
from math import comb


def subsets(mask):
    t = mask
    while t:
        yield t
        t = (t - 1) & mask


def bit(i):
    return 1 << i


def sign(s):
    return (-1)**s.bit_count()


def shuffle(a, n, odds):
    return (-1)**sum(((bit(i)-1) & odds & ~a).bit_count()
                     for i in range(n) if a & odds & bit(i))


def jet_value(a, marked, n):
    # Evaluate nonincident positions in the transition region of each bump.
    # The true input restricted to A is a separable polynomial jet there.
    # Nonincident values 2/3, 1/3 give nonzero contributions for disjoint A.
    # A common factor 3^n clears the denominator. At incident sites the
    # bump is one in a neighborhood and has all positive jets zero.
    original = 1
    complement = 1
    for i in range(n):
        degree = (i + a.bit_count()) % 4 if a & bit(i) else 0
        row = [(i + 1)**(k+1) * (-1)**(k+i) for k in range(4)]
        original *= 3 * row[degree]
        if not marked & bit(i):
            bump = [0] * 4
        elif a & bit(i):
            bump = [3, 0, 0, 0]
        else:
            bump = [1 + i % 2, i + 1, -(i + 3), 1]
        diff = [3 - bump[0], *(-x for x in bump[1:])]
        complement *= sum(comb(degree, j) * diff[j] * row[degree-j]
                          for j in range(degree+1))
    return original - complement, original


def blocks(n):
    full = (1 << n) - 1
    odds = sum(bit(i) for i in range(n) if i % 3 != 1)
    # Two components encode field and number. The former includes a fresh
    # complementary evaluation which changes with all untouched positions.
    j = {}
    for a in subsets(full):
        value = jet_value(a, full, n)[1] * shuffle(a, n, odds)
        j[a] = (value * (17 + (full ^ a)**2), value * ((a & odds).bit_count() % 2))
    meeting = {}
    failures = 0
    for marked in subsets(full):
        localized = [0, 0]
        paid = [0, 0]
        direct = [0, 0]
        for a in subsets(full):
            masked, original = jet_value(a, marked, n)
            if not a & marked and a == full:
                raise ValueError((a, marked))
            for k in range(2):
                value = j[a][k] // original * masked
                localized[k] += value
                if a & marked:
                    direct[k] += j[a][k]
                else:
                    paid[k] += value
        reading = tuple(localized[k] - paid[k] for k in range(2))
        if reading != tuple(direct):
            raise ValueError((n, marked, reading, direct))
        failures += localized != direct
        meeting[marked] = reading
    all_hits = {}
    for b in subsets(full):
        actual = tuple(-sum(sign(l) * meeting[l][k] for l in subsets(b)) for k in range(2))
        expected = tuple(sum(j[a][k] for a in j if a & b == b) for k in range(2))
        if actual != expected:
            raise ValueError((n, b, actual, expected))
        all_hits[b] = actual
    for b in subsets(full):
        exact = tuple(sum(sign(a ^ b) * all_hits[a][k] for a in j if a & b == b)
                      for k in range(2))
        if exact != j[b]:
            raise ValueError((n, b, exact, j[b]))
    return full * full, failures, len(all_hits)


def unions():
    # An earlier block may already carry a mark. Its extra incidence comes
    # with theta(A) - theta(B), never a second theta(A).
    count = 0
    for parts in product(range(3), repeat=6):
        a = sum(bit(i) for i, p in enumerate(parts) if p)
        b = sum(bit(i) for i, p in enumerate(parts) if p == 2)
        for marked in range(1 << 6):
            early = int(bool(b & marked))
            later = int(bool((a ^ b) & marked))
            if early + (1 - early)*later != int(bool(a & marked)):
                raise ValueError((a, b, marked))
            count += 1
    return count


def main():
    checks = [blocks(n) for n in range(1, 9)]
    pairs, detected, weights = map(sum, zip(*checks))
    if not detected or weights != 502:
        raise ValueError(checks)
    print(f"PASS {pairs} localized jets, {detected} detect a missing subtraction, "
          f"{weights} exact incidences, {unions()} block unions")


if __name__ == "__main__":
    main()
