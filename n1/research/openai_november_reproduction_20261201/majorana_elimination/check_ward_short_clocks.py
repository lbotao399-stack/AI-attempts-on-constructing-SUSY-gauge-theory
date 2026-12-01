"""Certify two thermal arc errors and matching finite-dimensional dual bounds."""
from fractions import Fraction as Q
from math import comb

# (period, centered, coefficients in millionths, lower/upper in millionths,
#  tight sample constraints). A negative node denotes the reverse arc at |node|/6000.
# The other nodes use the forward arc. Signs for the dual solve emerge from the solve.
CASES = [
    (36, False, [20226, -846065, 5551618, -11820135, 8094356],
     20226, 20230, [0, 2340, 5553, 675, 4207]),
    (36, True, [7981, -303792, 1798651, -3348328, 1845488],
     7981, 7985, [0, 2495, 5590, 736, 4337]),
    (36, False, [710, -63820, 934619, -5084408, 12893291, -15944524, 8264132],
     709, 713, [0, 1221, 3906, 323, 2501, 5164, -5408]),
    (36, True, [833, -71951, 1009472, -5220213, 12370701, -13752590, 5663748],
     833, 837, [0, 1263, 3975, 336, 2566, 5213, -5381]),
    (45, False, [47353, -1842450, 11214137, -21930501, 13511461],
     47353, 47357, [0, 2484, 5614, 723, 4359]),
    (45, True, [9625, -338290, 1850866, -3198150, 1675949],
     9626, 9630, [0, 2688, 5659, 798, 4536]),
    (45, False, [4731, -404984, 5625977, -28727693, 66931795, -72971707, 30541881],
     4731, 4735, [0, 1269, 3936, 339, 2566, 5117, -5623]),
    (45, True, [2290, -187096, 2477113, -11996201, 26252768, -26414495, 9865621],
     2289, 2294, [0, 1324, 4033, 354, 2655, 5190, -5599]),
]


def bernstein_nonnegative(power):
    """Prove a polynomial nonnegative on [0,1] by exact convex hulls."""
    n = len(power) - 1
    bern = [sum(power[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1))
            for i in range(n + 1)]
    pending = [(bern, 0)]
    while pending:
        coefficients, depth = pending.pop()
        if min(coefficients) >= 0:
            continue
        assert depth < 25 and coefficients[0] >= 0 and coefficients[-1] >= 0
        left, right = [], []
        while coefficients:
            left.append(coefficients[0])
            right.append(coefficients[-1])
            coefficients = [(a + b) / 2 for a, b in zip(coefficients, coefficients[1:])]
        pending.extend([(left, depth + 1), (right[::-1], depth + 1)])


def solve(matrix, rhs):
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for col in range(len(rows)):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        unit = rows[col][col]
        rows[col] = [v / unit for v in rows[col]]
        for i, row in enumerate(rows):
            if i != col:
                scale = row[col]
                rows[i] = [a - scale*b for a, b in zip(row, rows[col])]
    return [row[-1] for row in rows]


def certify(period, centered, coeff, lower, upper, nodes):
    n, k, d = period - 8, period // 3 - 4, len(coeff) - 1
    scale = 10**6
    anchor = int(not centered)
    target = [0] * (n + 1)
    if centered:
        target[k - 1], target[k + 1] = -scale // 2, scale // 2
    else:
        target[k] = scale
    assert sum(coeff) == anchor * scale
    residual = target.copy()
    for j, a in enumerate(coeff):
        residual[j] -= a
    for power in [residual, residual[::-1]]:
        for sign in [1, -1]:
            majorant = [sign * c for c in power]
            majorant[0] += upper
            majorant[-1] += upper
            bernstein_nonnegative(majorant)

    # Every admissible polynomial has a fixed constant after subtracting
    # its value at 1. Construct a signed functional annihilating the d free modes.
    readings, right = [], []
    for node in nodes:
        x = Q(abs(node), 6000)
        exponent = (lambda j: n-j) if node < 0 else (lambda j: j)
        weight = 1 + x**n
        constant = x**exponent(0)
        readings.append([(x**exponent(j) - constant) / weight for j in range(1, d+1)])
        target_value = sum(c * x**exponent(j) for j, c in enumerate(target) if c)
        right.append((target_value - anchor * scale * constant) / weight)
    transposed = list(zip(*readings))
    dual = solve(transposed + [[Q(1)] + [Q(0)] * d], [Q(0)] * d + [Q(1)])
    cost = sum(abs(x) for x in dual)
    bound = abs(sum(w*y for w, y in zip(dual, right))) / cost
    assert lower < bound < upper
    print(period, 'centered' if centered else 'mass', d, lower, upper, sum(map(abs, coeff)))


def check_centered_coefficients():
    """Exact binomial weights and all kernel signs, including the highest two modes."""
    def weights(size):
        return [Q((1 if j == 0 else 2) * comb(2*size, size+j), 4**size)
                for j in range(size+1)]

    for size in range(9, 49):
        full = weights(size)
        previous = weights(size-2) + [Q(0), Q(0)]
        centered = [(a-b)/2 for a, b in zip(full, previous)]
        assert sum(centered) == 0
        assert all(abs(c) <= Q(10, size)*(1+Q(j*j, size))*full[j]
                   for j, c in enumerate(centered))
        fourth = sum(w * (1+Q(j*j, size))**4 for j, w in enumerate(full))
        assert fourth <= 129
        for z in (Q(0), Q(1,4), Q(3,4), Q(1), Q(5,4), Q(2)):
            x = 2*z-1
            chebyshev = [1, x]
            for _ in range(2, size+1):
                chebyshev.append(2*x*chebyshev[-1]-chebyshev[-2])
            assert sum(c*t for c, t in zip(centered, chebyshev)) == (z**size-z**(size-2))/2
    print('centered Chebyshev expansion and fourth moments: 40 binomial orders')


if __name__ == '__main__':
    check_centered_coefficients()
    for case in CASES:
        certify(*case)
