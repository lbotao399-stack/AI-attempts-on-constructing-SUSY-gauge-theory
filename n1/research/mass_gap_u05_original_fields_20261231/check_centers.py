"""Recenter noncommuting products on both sides of a positive form.

All components are Gaussian integers. The small bounds keep every component and
intermediate product inside the exact binary64 integer range. The full matrices
are checked before using the vector state.
"""
from itertools import product
from random import Random
from fractions import Fraction


def require(ok, label):
    if not ok:
        raise SystemExit("FAIL " + label)


I = (1, 0, 0, 1)
Z = (0, 0, 0, 0)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(t, a):
    return tuple(t*x for x in a)


def mul(a, b):
    return (a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3],
            a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3])


def adj(a):
    return tuple(a[j].conjugate() for j in (0, 2, 1, 3))


def raw(w, operators):
    p = I
    for j in w:
        p = mul(p, operators[j])
    return p


def centered(w, operators, centers):
    return raw(w, [add(x, scale(-z, I)) for x, z in zip(operators, centers)])


def expand(w, operators, correction, *, reflect=False, reverse=True, conjugate=True):
    # Deleting a position contributes one scalar. Equal marks remain distinct positions.
    value = Z
    for keep in product([False, True], repeat=len(w)):
        c = 1
        sub = []
        for a, h in zip(w, keep):
            if h:
                sub.append(a)
            else:
                c *= correction[a]
        m = raw(sub, operators)
        if reflect:
            if conjugate:
                c = c.conjugate()
            if reverse:
                m = adj(m)
            else:
                m = raw(sub, [adj(x) for x in operators])
        value = add(value, scale(c, m))
    return value


def main():
    rng = Random(431059)

    def z():
        return complex(rng.randrange(-2, 3), rng.randrange(-2, 3))

    count = bad_order = bad_star = gram = repeated = 0
    for _ in range(16):
        ops = [tuple(z() for _ in range(4)) for _ in range(3)]
        given = [z() for _ in ops]
        true = [x[0] for x in ops]
        old = [add(x, scale(-y, I)) for x, y in zip(ops, given)]
        require(any(mul(x, y) != mul(y, x) for x in old for y in old), "commuting sample")
        shift = [a-b for a, b in zip(given, true)]
        for j in range(3):
            require(centered((j,), ops, true)[0] == 0, "one-point subtraction")
        words = [w for k in range(5) for w in product(range(3), repeat=k)]
        left = right = Z
        for w in words:
            v = centered(w, ops, true)
            a = expand(w, old, shift)
            b = expand(w, old, shift, reflect=True)
            require(a == v and b == adj(v), "two-sided expansion")
            bad_order += expand(w, old, shift, reflect=True, reverse=False) != b
            bad_star += expand(w, old, shift, reflect=True, conjugate=False) != b
            c = z()
            left = add(left, scale(c.conjugate(), b))
            right = add(right, scale(c, a))
            count += 1
            repeated += len(set(w)) < len(w)
        t = mul(left, right)[0]
        require(left == adj(right) and t.imag == 0 and t.real >= 0, "recentered Gram form")
        require(t == right[0].conjugate()*right[0]+right[2].conjugate()*right[2], "Gram value")
        gram += 1
    require(min(bad_star, bad_order) > 300, "mutation sensitivity")
    # Pointwise o(1) in the coefficients alone is insufficient. In this sequence
    # the unperturbed rank-one Gram matrix has entries 1, N, N, N^2. A left
    # defect of -1/N multiplying the off-diagonal N survives in the limit.
    for n in range(1, 51):
        left = (1, -Fraction(2, n))
        right = (1, 0)
        matrix = ((1, n), (n, n*n))
        cross = sum(left[i]*matrix[i][j]*right[j] for i in range(2) for j in range(2))
        require(cross == -1 and max(abs(a-b) for a, b in zip(left, right)) == Fraction(2, n),
                "unbounded entries can preserve a negative defect")
    print(f"PASS {count} words, {repeated} with repeated marks, {gram} Gram forms, "
          f"{bad_order} wrong orders, {bad_star} missed conjugations detected")


if __name__ == "__main__":
    main()
