"""Exact powers of beta in depth.md. No analytic estimate is tested."""

from fractions import Fraction as Q
import json


def main():
    alpha = Q(2, 3) + Q(1, 200000)
    depth, block = 12000, 666
    size, saving = Q(1, 200), Q(1, 50)
    height = Q(19, 25)
    cost, enlarged = 1 + 3 * alpha, 3 + Q(1, 100000)
    assert Q(2, 3) < alpha < height < Q(4, 5)
    assert cost == 3 + Q(3, 200000)
    assert enlarged < cost < min(4 * height, Q(7, 2), 4)
    assert (alpha - 1) / 2 < 0 and (height - 1) / 2 < 0

    one, two = 3 * alpha / 2 - 1, alpha - 1
    assert two < 0 < one
    all_first = block * one + alpha * (8 - Q(block // 3, 25))
    assert 8 + Q(3 * block, 2) - Q(block // 3, 25) > 0
    mixed = max((block - j) * one + j * two for j in range(1, block + 1))
    assert all_first < -Q(29, 50) and mixed < -Q(8, 25)
    assert (block - 1) * one < size
    assert divmod(depth, block) == (18, 12)
    for i in range(depth + 1):
        complete, tail = divmod(i, block)
        prefix = -Q(8, 25) * complete + tail * one
        assert prefix < size
    assert prefix < -Q(7, 2)

    smooth = max(
        size + two,
        size - 1 + alpha * (Q(3, 2) - Q(1, 25)),
        size - 2 + alpha * (3 - Q(1, 25)),
        size - 2 + alpha * Q(29, 10),
    )
    assert smooth < -saving
    assert size - Q(1, 2) < 0
    assert size - 1 - 6 < -cost
    assert max(two, size - 1, size - 2 + 3 * alpha / 2, size - 1 + alpha) < -saving
    assert 24 < 63
    print(json.dumps({
        "all_first": str(all_first), "alpha": str(alpha), "block": block,
        "cost": str(cost), "depth": depth, "enlarged": str(enlarged),
        "mixed": str(mixed), "prefixes": depth + 1, "smooth": str(smooth),
        "terminal": str(prefix),
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
