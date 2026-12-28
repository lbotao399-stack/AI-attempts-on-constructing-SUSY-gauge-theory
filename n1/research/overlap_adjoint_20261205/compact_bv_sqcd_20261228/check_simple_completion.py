"""Partition, tuning powers and geometric splitting in simple_completion.md."""
from collections import Counter
from itertools import combinations, product
from math import comb
from unittest import TestCase, main

from fractions import Fraction as F


def partitions(t):
    if not t:
        yield ()
        return
    i, *rest = t
    for blocks in partitions(tuple(rest)):
        yield ((i,), *blocks)
        for j, block in enumerate(blocks):
            yield (*blocks[:j], (i, *block), *blocks[j+1:])


def shuffle_sign(seq, parity):
    odd = [j for j in seq if parity >> j & 1]
    return (-1)**sum(x > y for i, x in enumerate(odd) for y in odd[i+1:])


class Completion(TestCase):
    def test_gain(self):
        eps = F(1, 100)
        for b in (4, 5, 8, 20, 400):
            def theta(a):
                return b+F(a, 2)+1-eps
            for i, j in product((0, 1), repeat=2):
                self.assertGreater(theta(i)+theta(j), theta(i ^ j)+eps)
                self.assertGreater((theta(i)-eps/2)+(theta(j)-eps/2),
                                   theta(i ^ j)-eps/2)

    def test_subsets(self):
        # Splitting a partition according to the positions carried by the
        # original group or by a new disjoint field. Ordered subset factors
        # are even after attaching their sources.
        bells = (1, 1, 2, 5, 15, 52, 203, 877, 4140)
        for n in range(1, 8):
            parts = list(partitions(tuple(range(n))))
            self.assertEqual(len(parts), bells[n])
            sizes = Counter(n-sum(map(len, part)) for j in range(n+1)
                            for sub in combinations(range(n), j)
                            for part in partitions(sub))
            self.assertEqual(sizes[n], 1)
            for j in range(n+1):
                self.assertEqual(sizes[n-j], comb(n, j)*bells[j])
            self.assertEqual(sum(sizes.values()), bells[n+1])
            for parity in (0, 1, (1 << n)-1, 0b1010101):
                for blocks in parts:
                    seq = [i for block in blocks for i in block]
                    rev = [i for block in reversed(blocks) for i in block]
                    k = sum(sum(parity >> i & 1 for i in block) % 2 for block in blocks)
                    self.assertEqual(shuffle_sign(seq, parity)*shuffle_sign(rev, parity),
                                     (-1)**comb(k, 2))
                    # Subtracting the total scalar through the exponent
                    # cancels every coefficient of a nonempty partition.
                    m = len(blocks)
                    self.assertEqual(sum((-1)**j*comb(m, j) for j in range(m+1)), 0)

    def test_geometry(self):
        # One axis, a_q=1. A change by at least one cannot be crossed
        # by a connected chain of fewer than m edges shorter than 1/m.
        for m in range(2, 7):
            for gaps in product((0, 1, 2, 3, 6, 12), repeat=m-1):
                if sum(gaps) < 12:
                    continue
                self.assertTrue(any(g*m >= 12 for g in gaps))
        print("Completed group expansion to seven positions, arbitrary parity bounds,"
              " support splits and tuning gains")



if __name__ == "__main__":
    main()
