"""Finite checks of the labeled selection and exponents in Local cubic rows."""
from collections import Counter
from fractions import Fraction
from hashlib import sha1
from itertools import product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
COUNTS = Counter()


def check(key, claim):
    if not claim:
        raise AssertionError(key)
    COUNTS[key] += 1


def blob(file):
    data = file.read_bytes()
    return sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sources():
    proof = HERE / "overlap_local_cubic_rows_dec28.md"
    review = HERE / "local_cubic_rows_review_dec28.md"
    check("proof", blob(proof) == "79cf508da1577186b163aab2caf39d550ecbc2d9")
    check("review", blob(review) == "1811e7cd45b1a77efb15bcd56369a29d23cfb84f")
    for f in (proof, review):
        for path in re.findall(r"\]\(([\w./-]+\.md)\)", f.read_text()):
            check("link", (HERE / path).is_file())
    pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", proof.read_text())
    check("coverage", len(pins) == len(set(pins)) == 19)
    for path, h in pins:
        check("input", blob(HERE / path) == h)


def parity(order):
    return sum(x > y for i, x in enumerate(order) for y in order[i+1:]) % 2


def extract(order, marked):
    work = list(order)
    sign = 0
    for i, label in enumerate(marked):
        j = work.index(label)
        sign += j - i
        work.insert(i, work.pop(j))
    return work, sign % 2


def mark_rows():
    # 0 centered, 1,2 equation/ordinary local, 3,4 equation/ordinary path.
    # All scalar pairs have distinct exterior positions outside the cubics.
    count = Counter()
    for word in product(range(5), repeat=6):
        sites = tuple(i for i, x in enumerate(word) if x)
        hits = Counter(i//3 for i in sites)
        rows = {k for k in hits if hits[k] >= 2}
        direct = tuple(i for i in sites if i//3 in rows)
        chosen = all(i in direct for i in sites if word[i] <= 2)
        parts = tuple(word[i:i+3] for i in (0, 3))
        check("selection", chosen == all(all(x not in (1, 2) for x in w)
                                         or w.count(0) <= 1 for w in parts))
        if not chosen:
            continue
        p = sum(hits[k] == 2 for k in rows)
        r = len(rows)
        j = sum(word[i] in (2, 4) for i in direct)
        local = sum(all(x in (1, 2) for x in w) for w in parts)
        check("disjoint triples", 0 <= local <= r-p and len(direct) == 3*r-p)
        check("root powers", sum(3 if word[i] in (1, 3) else 5 for i in direct)
              - r - 8*r == -3*p + 2*j)
        count[r] += 1
        # Insert one extra local mixed pair and one birth. Compare direct
        # ordered extraction with moving each designated block out first.
        slots = tuple(range(10))
        marked = (7, 6, 8, 9) + direct
        for order in (slots, slots[::-1], slots[::2] + slots[1::2]):
            after, first = extract(order, marked)
            check("ordered sign", (parity(after)+first) % 2 == parity(order))
            left = [k for k in order if k not in marked]
            check("unmarked order", after == list(marked)+left)
            shifted = direct + (7, 6, 8, 9)
            other, second = extract(order, shifted)
            check("commuting pairs", first == second and other == list(shifted)+left)
    # No multiple hit on one cubic gives 1+3*2 choices. At least two
    # shifts give 3*4^2+4^3 choices, including every ordinary third hit.
    check("multiplicity", count == {0: 7**2, 1: 2*7*112, 2: 112**2})


def powers():
    Q = Fraction
    check("annulus", Q(2, 3)-Q(1, 4) == Q(5, 12))
    check("excluded fraction", 3-4*Q(2, 3) == Q(1, 3))
    check("cover", Q(4, 3)-Q(2, 5) == Q(14, 15))
    for k in range(129):
        check("ordinary cycles", (1+2*k) % 2 == 1)
        check("remaining power", 3*k*Q(1, 4) - Q(3, 2) + (Q(3, 2) if k <= 2 else 0)
              >= (Q(1, 4) if k else 0))
        for p in range(k+1):
            check("double price", p*Q(3, 2)-p*Q(7, 4) == -Q(p, 4))
            check("triple price", Q(p, 30) + Q(k-p, 2) >= Q(k, 30))


if __name__ == "__main__":
    sources()
    mark_rows()
    powers()
    for key, count in sorted(COUNTS.items()):
        print(key, count)
    print("PASS", sum(COUNTS.values()), "finite checks")
