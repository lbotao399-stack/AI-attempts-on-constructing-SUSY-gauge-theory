"""Check simultaneous saturation and strict comparisons, including equality."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from paired_bounds import propagated, scalar, strict_floor


def check():
    # All upper constraints point from a finer depth to a coarser one.
    # For an independent calculation enumerate the first active cap.
    count = 0
    for n in range(1, 7):
        sides = [32*3**(j+(j//2)) for j in range(n+1)]
        for costs in product([Q(1), Q(3, 2), Q(7)], repeat=n):
            caps = [Q(7, 2**(j*j+1)) for j in range(n+1)]
            result = []
            for i in range(n+1):
                price = Q(1)
                cumulative = Q(0)
                candidates = [caps[i]]
                for j in range(i, n):
                    price *= costs[j]
                    cumulative += price/2**(n-j)
                    candidates.append(cumulative+price*caps[j+1])
                result.append(min(candidates))
            assert tuple(result) == propagated(caps, costs)
            assert scalar(caps, costs, sides, 1) == sum(
                x*s**4 for x, s in zip(result[1:], sides[1:]))
            count += 1
    assert scalar([2], [], [32]) == 2*32**4
    # A consistency test in rational units, with arbitrarily small differences.
    eps = Q(1, 10**60)
    for b, s, p, m, h in product([Q(1, 8), Q(9)], [Q(1), Q(200)],
                                [Q(0), eps], [Q(0), eps], [Q(0), eps]):
        x = s/(3*b)
        slack = s-p-m-h-b*x
        f = slack**16/b**15
        assert not strict_floor(x, b, s, p, m, h, f)
        assert strict_floor(x-eps, b, s, p, m, h, f)
        assert not strict_floor(x+eps, b, s, p, m, h, f)
        assert not strict_floor(2*s/b, b, s, p, m, h, 0)
    print(count, "undivided recurrences and 128 strict tests passed")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
