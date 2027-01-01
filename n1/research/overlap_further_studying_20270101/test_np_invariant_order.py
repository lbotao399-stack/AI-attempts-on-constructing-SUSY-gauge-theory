"""Exact checks of the commutator test on a graded algebra, without charge data."""
from itertools import product
from functools import lru_cache

# One polynomial and two exterior variables. Truncated shifts are represented
# by the binomial substitution z -> z+u, never evaluated at u=0 prematurely.
from math import comb

def times(a, b):
    z, mask = a
    w, bits = b
    if bits & mask:
        return 0, (0, 0)
    return (-1 if mask & 2 and bits & 1 else 1), (z+w, mask | bits)


def parity(m):
    return m[1].bit_count() % 2


def mul(a, b):
    k, l = times(a[0], b[0])
    h, r = times(a[1], b[1])
    return k*h*(-1)**(parity(a[1])*parity(b[0])), (l, r)


def add(total, n, index):
    if n:
        total[index] = total.get(index, 0)+n
        if not total[index]:
            del total[index]


def shifted(a):
    x, y = a
    for i in range(x[0]+1):
        n, p = times((x[0]-i, x[1]), y)
        if n:
            yield comb(x[0], i)*n, i, p


def op(x, order):
    # d/dtheta_1 followed by order-1 even derivatives
    z, mask = x
    if not (mask & 1) or z < order-1:
        return 0, (0, 0)
    n = 1
    for i in range(order-1):
        n *= z-i
    return n, (z-order+1, mask-1)


@lru_cache(None)
def defect(a, order):
    x, y = a
    answer = {}
    for n, i, p in shifted(a):
        h, s = op(p, order)
        add(answer, n*h, (i, s))
    for q, target in enumerate((x, y)):
        h, v = op(target, order)
        if q:
            h *= (-1)**parity(x)
        for n, i, p in shifted((x, v) if q else (v, y)):
            add(answer, -h*n, (i, p))
    return answer


@lru_cache(None)
def differences(blocks, term, order):
    if not blocks:
        return defect(term, order)
    head, tail = blocks[0], blocks[1:]
    sign, combined = mul(head, term)
    answer = {}
    if sign:
        for key, n in differences(tail, combined, order).items():
            add(answer, sign*n, key)
    deg = sum(parity(x)+parity(y) for x, y in tail)+1
    sign = (-1)**(deg*sum(parity(a) for a in head))
    for n, i, p in shifted(head):
        for (j, value), weight in differences(tail, term, order).items():
            k, v = times(p, value)
            add(answer, -sign*k*n*weight, (i+j, v))
    return answer


def verify():
    unit = (0, 0)
    inputs = [(1, 0), (0, 1), (1, 2)]
    blocks = [(x, unit) for x in inputs] + [(unit, x) for x in inputs]
    trials = 0
    for order in range(1, 4):
        for test in ((unit, unit), ((3, 0), (2, 2)), ((0, 1), (2, 0))):
            for args in product(blocks, repeat=order+1):
                assert not differences(args, test, order)
                trials += 1
        if order > 1:
            # Mixed differences kill the two single-input parts. Test the
            # surviving constant-excess term, as well as nonzero shifts.
            args = (((1, 0), unit),)*(order-1) + ((unit, (0, 1)),)
            assert differences(args, (unit, unit), order)[0, unit] != 0
    print("graded order tests and excess projections", trials)


if __name__ == "__main__":
    verify()
