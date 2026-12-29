"""Check the ordered graded product and crossed kinetic term on an exterior basis."""
from itertools import product


def multiply(left, right):
    a, x = left
    b, y = right
    if not a or not b or x & y:
        return 0, 0
    swaps = sum((y & (i - 1)).bit_count() for i in BITS if x & i)
    return a * b * (-1)**swaps, x | y


def delete(i, term):
    a, x = term
    if not x & i:
        return 0, 0
    return a * (-1)**((x & (i - 1)).bit_count()), x ^ i


def add(total, term, factor):
    a, x = term
    total[x] = total.get(x, 0) + factor * a
    if not total[x]:
        del total[x]


def check_basis(x, y):
    t, u = (1, x), (1, y)
    tu = multiply(t, u)
    lhs, cross, double = {}, {}, {}
    for s, i in enumerate(BITS):
        for r, j in enumerate(BITS):
            if i == j:
                continue
            # A skew kernel with all off-diagonal entries nonzero.
            b = (r - s) * (r + s + 1)
            add(lhs, delete(i, delete(j, tu)), b)
            add(lhs, multiply(delete(i, delete(j, t)), u), -b)
            add(cross, multiply(delete(i, t), delete(j, u)), 2 * b)
            add(double, multiply(t, delete(i, delete(j, u))), b)
    rhs = dict(double)
    for z, k in cross.items():
        add(rhs, (k, z), 1)
    if lhs != rhs:
        raise ValueError((x, y, lhs, rhs))
    return lhs != double, lhs != cross, bool(x & y and cross)


BITS = [1 << j for j in range(6)]


def main():
    count = cross = same = repeated = 0
    for x, y in product(range(64), repeat=2):
        if x.bit_count() % 2:
            continue
        a, b, c = check_basis(x, y)
        count += 1
        cross += a
        same += b
        repeated += c
    if not cross or not same or not repeated or count != 2048:
        raise ValueError((count, cross, same, repeated))
    print(f"PASS {count} exterior pairs, {cross} detect cross deletion, "
          f"{same} detect double deletion, {repeated} overlapping inputs with cross term")


if __name__ == "__main__":
    main()
