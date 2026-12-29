#!/usr/bin/env python3
"""Exact arithmetic for overlap_all_equations_dec29.md (Issue 305).

Input blobs, exponents and counts only. No estimate or limit is tested.
"""
from fractions import Fraction as F
from hashlib import sha1
from pathlib import Path
import re

NOTE = "overlap_all_equations_dec29.md"
COUNT = {}


def check(name, fact, *data):
    if not fact:
        raise AssertionError((name, *data))
    COUNT[name] = COUNT.get(name, 0) + 1


def inputs():
    root = Path(__file__).resolve().parent
    text = (root / NOTE).read_text()
    refs = re.findall(r"\]\(([^:()\s]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", text)
    check("reference count", len(refs) == text.count("\n* [") == 17, len(refs))
    for file, pin in refs:
        data = (root / file).read_bytes()
        check("input blobs", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin, file)


def exponents():
    reading = F(14, 5)          # charge gain of one positive reading, Cuts section 2
    gain = reading / 2          # after Cauchy-Schwarz, Cuts (1)
    mean = gain / 2             # after the geometric mean, Averages section 3
    check("gains", (gain, mean) == (F(7, 5), F(7, 10)))
    eps, row = F(1, 100), F(9, 2) - 4
    check("rows of the current", (row - gain, row - mean) == (F(-9, 10), F(-1, 5)))
    check("selected null row", row + eps - gain == F(-89, 100) < 0)
    check("null row in the mean", row + eps - mean == F(-19, 100) < 0)
    # Near row: threshold power 1/40 beats the counts exp(C y^(1/100)).
    check("near row", F(1, 40) > F(1, 100) and F(9, 10) - eps > 0)
    # Equations (14): the difference keeps a gain of at least 1/20 with loss 2 eps.
    check("difference", -1 + 2 * eps <= F(-1, 20))
    # Odd top weights: the mean fails after 9/2, the direct gain after 9/2 as well.
    good = [w for w in (F(9, 2) + k for k in range(6)) if w - 4 < mean]
    check("last odd weight", good == [F(9, 2)] and F(11, 2) - 4 > gain)


def counts():
    clover, letter, spin = 6, 4, 4
    check("rows of weight 9/2", (clover * spin, letter * 4) == (24, 16))
    check("rows of weight 4", letter * spin == 16)
    even = 5 * 6 + 85, 6 + 69, 4 * 6 + 16
    odd = 5 * 24 + 196, 24 + 156, 4 * 24 + 40
    for total, free, null in (even, odd):
        check("labels = quotient + null", total == free + null, total, free, null)


if __name__ == "__main__":
    for test in (inputs, exponents, counts):
        test()
    for key, value in sorted(COUNT.items()):
        print(f"{key}: {value}")
    print(f"PASS {sum(COUNT.values())} exact checks")
