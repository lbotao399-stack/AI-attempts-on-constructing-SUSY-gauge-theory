"""Check the reflection packing step of heat_local.md on non-tiling circles."""
from itertools import combinations, product
from random import Random
from unittest import TestCase, main


def cells(n, arr):
    return [(i+j) % n for i, m in arr for j in range(m)]


def half(n, arr, t):
    """Physical positions on the half beginning at t. None for a split."""
    h = n//2
    inside = []
    for i, m in arr:
        j = (i-t) % n
        if j < h < j+m or n < j+m:
            return None
        if j < h:
            inside.append((j, m))
    return inside


def doubled(n, x):
    return x+[(n-j-m, m) for j, m in x]


def increase(n, arr):
    # Return a doubled arrangement with strictly more retained objects.
    # The second branch is essential, for instance with antipodal pairs.
    L = max(m for _, m in arr)
    assert len(arr)*4*L < n
    for t in range(n):
        u = half(n, arr, t)
        if u is not None and len(u)*2 > len(arr):
            return doubled(n, u), 1
    h = n//2
    occupied = set(cells(h, arr))
    t = next(j for j in range(h) if (j-1) % h in occupied
             and all((j+k) % h not in occupied for k in range(L)))
    end = next((j+m) % n for j, m in arr if (j+m) % h == t)
    inside = half(n, arr, end-h)
    length = next(m for j, m in inside if j+m == h)
    balanced = doubled(n, inside)
    assert len(balanced) == len(arr)
    larger = half(n, balanced, length)
    assert larger is not None and len(larger) == len(inside)+1
    return doubled(n, larger), 2


class Packing(TestCase):
    def one(self, n, arr):
        z, cost = increase(n, arr)
        self.assertGreater(len(z), len(arr))
        active = cells(n, z)
        self.assertEqual(len(active), len(set(active)))
        self.assertTrue(all(m in {r for _, r in arr} for _, m in z))
        return cost

    def test_arrangements(self):
        hist = {1: 0, 2: 0}
        for n in (6, 10, 14, 16, 18, 22, 26):
            for count in range(1, min(4, (n-1)//4)+1):
                # Pin one object at zero by cyclic translation.
                widths = range(1, min(4, (n-1)//(4*count))+1)
                for rest in combinations(range(1, n), count-1):
                    for lens in product(widths, repeat=count):
                        arr = list(zip((0, *rest), lens, strict=True))
                        if len(set(cells(n, arr))) != sum(lens):
                            continue
                        hist[self.one(n, arr)] += 1
        print("strict improvement in one or two steps", hist)
        self.assertGreater(hist[2], 20)

    def test_random_opposite(self):
        rng = Random(3923)
        n = 512
        for _ in range(120):
            a = list(zip((0, 27, 91, 143, 220), rng.choices(range(1, 13), k=5), strict=True))
            arr = a+[(i+n//2, l) for i, l in a]
            self.assertEqual(self.one(n, arr), 2)


if __name__ == "__main__":
    main()
