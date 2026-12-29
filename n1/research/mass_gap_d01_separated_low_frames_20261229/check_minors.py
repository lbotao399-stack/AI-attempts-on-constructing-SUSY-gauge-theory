"""Check paired replacement and bordered minors with exact Gaussian integers.

The primary oracle expands the compulsory top and then the remaining
Pfaffian. It never constructs the augmented matrix. Its comparison uses
fraction-free determinants, independently of the matching enumeration.
"""
from functools import lru_cache
from itertools import combinations
from random import Random


O, I = (0, 0), (1, 0)
rng = Random(3051229)
counts = {}


def check(tag, ok):
    if not ok:
        raise ValueError((tag, counts))
    counts[tag] = counts.get(tag, 0) + 1


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def minus(z):
    return -z[0], -z[1]


def star(z):
    return z[0], -z[1]


def mul(z, w):
    return z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0]


def weight(z):
    return z[0]**2 + z[1]**2


def exact(z, w):
    a, b = mul(z, star(w))
    q = weight(w)
    if a % q or b % q:
        raise ArithmeticError("non-exact division in elimination")
    return a//q, b//q


def determinant(rows):
    n = len(rows)
    if any(len(row) != n for row in rows):
        raise ValueError("non-square")
    if not n:
        return I
    a = [list(row) for row in rows]
    d, sign = I, 1
    for i in range(n-1):
        j = next((t for t in range(i, n) if a[t][i] != O), n)
        if j == n:
            return O
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        p = a[i][i]
        for k in range(i+1, n):
            for l in range(i+1, n):
                a[k][l] = exact(add(mul(a[k][l], p), minus(mul(a[k][i], a[i][l]))), d)
        d = p
    return a[-1][-1] if sign == 1 else minus(a[-1][-1])


def random_line(n):
    row = [(rng.randint(-2, 2), rng.randint(-2, 2)) for _ in range(2*n)]
    partner = []
    for j in range(n):
        partner.extend([minus(star(row[2*j+1])), star(row[2*j])])
    return [row, partner]


def mixed(f, e, k, m, z):
    v = O
    for t, d in enumerate(z):
        i, j = 2*(k+t), 2*(m+t)
        skew = add(mul(f[i], e[j+1]), minus(mul(f[i+1], e[j])))
        v = add(v, mul((d, 0), skew))
    return v


def border(u, v, k, m, z):
    return ([[mixed(x, y, k, m, z) for y in v] + x[:2*k] for x in u] +
            [[y[j] for y in v] + [O]*(2*k) for j in range(2*m)])


def exterior(u, v, k, m, z):
    n = len(u)
    if n-2*k != len(v)-2*m or n < 2*k:
        return O

    @lru_cache(maxsize=None)
    def kernel_minor(data):
        if not data:
            return I
        val = O
        for j, x in enumerate(data[0]):
            if x != O:
                term = mul(x, kernel_minor(tuple(row[:j] + row[j+1:] for row in data[1:])))
                val = add(val, minus(term) if j % 2 else term)
        return val

    @lru_cache(maxsize=None)
    def contraction(i, j):
        # Independent contraction by direct action of each skew block on the row.
        values = []
        for a, c in enumerate(z):
            x, y = v[j][2*m+2*a:2*m+2*a+2]
            values.extend([mul((c, 0), y), mul((-c, 0), x)])
        res = O
        for x, y in zip(u[i][2*k:], values, strict=True):
            res = add(res, mul(x, y))
        return res

    @lru_cache(maxsize=None)
    def pf(rows, cols):
        if not rows:
            return I
        value = O
        for j, col in enumerate(cols):
            link = contraction(rows[0], col)
            if link == O:
                continue
            term = mul(link, pf(rows[1:], cols[:j]+cols[j+1:]))
            value = add(value, minus(term) if (len(rows)-1+j) % 2 else term)
        return value

    def slots(a, h):
        for choice in combinations(range(len(a)), 2*h):
            c = kernel_minor(tuple(tuple(a[j][:2*h]) for j in choice))
            if c == O:
                continue
            sign = (sum(choice) - h*(2*h-1)) % 2
            rest = tuple(j for j in range(len(a)) if j not in choice)
            yield rest, minus(c) if sign else c

    value = O
    pos, neg = list(slots(u, k)), list(slots(v, m))
    for rows, s in pos:
        for cols, t in neg:
            value = add(value, mul(mul(s, t), pf(rows, cols)))
    return value


def case(k, m, l, deficient, large, tied):
    # In normalized units each d in z corresponds to c = 1/sqrt(1+d^2).
    z = [(10**35 if large else 7) if j == 0 or tied else 4 for j in range(l)] + [2, 1]
    u = sum((random_line(k+len(z)) for _ in range(k+l)), [])
    v = sum((random_line(m+len(z)) for _ in range(m+l)), [])
    f, e = random_line(k+len(z)), random_line(m+len(z))
    if deficient:
        if k and u:
            for row in u:
                row[:2] = [O, O]
        elif m and v:
            for row in v:
                row[:2] = [O, O]
        elif u:
            u[:2] = [[O]*len(u[0]) for _ in range(2)]
        else:
            return

    def read(a, b):
        value = determinant(border(a, b, k, m, z))
        check("paired sign", value[1] == 0 and value[0] >= 0)
        check("independent top and Pfaffian", weight(exterior(a, b, k, m, z)) == weight(value))
        return value[0]

    d = read(u, v)
    check("deficiency" if deficient else "full test", d == 0 if deficient else d > 0)
    if deficient:
        check("opposite insufficiency", exterior(u + f[:1], v + e[:1], k, m, z) == O)
    for j in range(k+l):
        i = 2*j
        r = read(u[:i] + f + u[i+2:], v)
        x, y = [determinant(border(u[:t] + f[:1] + u[t+1:], v, k, m, z))
                for t in (i, i+1)]
        check("replacement", d*r == weight(x) + weight(y))
    r = read(u+f, v+e)
    p = [determinant(border(u+f[:1], v+[coord], k, m, z)) for coord in e]
    check("appended pair", d*r == sum(map(weight, p)))
    for j in range(2):
        check("singleton expansion", weight(p[j]) ==
              weight(exterior(u+f[:1], v+[e[j]], k, m, z)))
    if d and m:
        # A minus kernel column in the border is required for the scalar subtraction.
        augmented = border(u+f[:1], v+e[:1], k, m, z)
        for j in range(2*m):
            augmented[len(u)+1+j][len(v)] = O
        check("kernel correction retained", determinant(augmented) != p[0])


def main():
    for k, m, l in [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3),
                    (1, 1, 0), (1, 1, 1), (1, 1, 2), (2, 0, 0),
                    (0, 2, 0), (2, 0, 1), (0, 2, 1), (2, 2, 0)]:
        for j in range(12):
            case(k, m, l, j % 3 == 0, j % 2, j % 5 == 0)
    for tag, quantity in counts.items():
        print(quantity, tag)
    print("PASS", sum(counts.values()), "exact Gaussian integer checks")


if __name__ == "__main__":
    main()
