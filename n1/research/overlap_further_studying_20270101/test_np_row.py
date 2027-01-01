"""Check the centered action derivative on all words of a six-letter exterior algebra."""
from fractions import Fraction as F
from itertools import product


def add(*ps):
    ans = {}
    for p in ps:
        for k, v in p.items():
            ans[k] = ans.get(k, 0)+v
    return {k: v for k, v in ans.items() if v}


def scale(a, p):
    return {k: v*a for k, v in p.items() if a*v}


def toggle(i, p, delete=False):
    bit = 1 << i
    return {k ^ bit: v*(-1)**((k & (bit-1)).bit_count()) for k, v in p.items()
            if bool(k & bit) == delete}


def x(i, p):
    return toggle(i, p)


def d(i, p):
    return toggle(i, p, True)


n = 6
inds = range(n)
# P = C^{-1}, A = C dot(D), B = dot(D) C^{-1}.
P = [[(-1)**(i//2 + i) if i ^ j == 1 else 0 for j in inds] for i in inds]
A = [[(i-j)*((i*j+1) % 5+1) for j in inds] for i in inds]


def matmul(a, b):
    return [[sum(a[i][r]*b[r][j] for r in inds) for j in inds] for i in inds]


D = matmul(P, A)
B = matmul(D, P)
tr = sum(D[k][k] for k in inds)


def T(w, sign):
    result = w
    for r in range(1, n//2+1):
        w = add(*(scale(F(sign*P[i][j], r), d(j, d(i, w)))
                  for i in inds for j in range(i+1, n)))
        result = add(result, w)
    return result


def action(w):
    return add(*(scale(A[i][j], x(i, x(j, w))) for i in inds for j in range(i+1, n)))


def dx(i, w):
    return add(*(scale(D[i][j], x(j, w)) for j in inds))


def check():
    surviving = 0
    for mask, i in product(range(1 << n), inds):
        w = {mask: 1}
        assert T(T(w, 1), -1) == w
        lhs = T(action(T(x(i, w), 1)), -1)
        # Expansion on the insertion and its spectator, in field order.
        one_deletion = add(*(dx(l, d(l, w)) for l in inds))
        crossed = add(*(scale(B[i][l], d(l, w)) for l in inds))
        twice = add(*(scale(B[l][k], d(l, d(k, w))) for l in inds
                      for k in range(l+1, n)))
        rhs = add(action(x(i, w)), scale(F(tr, 2), x(i, w)), scale(-1, dx(i, w)),
                  scale(-1, x(i, one_deletion)), crossed, scale(-1, x(i, twice)))
        assert lhs == rhs, (i, mask, lhs, rhs)
        if mask.bit_count() == 3 and x(i, one_deletion):
            surviving += 1
    assert surviving > 0
    print("384 centered identities passed")
    print(surviving, "three-slot probes have a nonempty degree-four deletion term")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
