"""Three-region splice, weighted masks and the sharp power in a shell test."""
from fractions import Fraction as Q
from itertools import product
from random import Random


rng = Random(0x3051482)
count = {}


def check(label, condition):
    if not condition:
        raise ValueError((label, count))
    count[label] = count.get(label, 0) + 1


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Q(0))


def norm(a):
    return dot(a, a)


def add(a, b, s=1):
    return [x+s*y for x, y in zip(a, b, strict=True)]


def image(row, matrix):
    return [dot(row, col) for col in zip(*matrix, strict=True)]


def solve(matrix, y):
    # Solve the row equation x * matrix = y.
    n = len(y)
    m = [list(col) + [t] for col, t in zip(zip(*matrix, strict=True), y, strict=True)]
    for j in range(n):
        i = next(i for i in range(j, n) if m[i][j])
        m[j], m[i] = m[i], m[j]
        m[j] = [Q(a, m[j][j]) for a in m[j]]
        for i in range(n):
            if i != j:
                m[i] = add(m[i], m[j], -m[i][j])
    x = [row[-1] for row in m]
    check("solve", image(x, matrix) == y)
    return x


def basis(k, position, n):
    # Three separated frames use the first three spaces of a Walsh transform.
    # These are one-coordinate calculations tensor the quaternion identity.
    out = []
    for freq in range(4):
        for j in range(k):
            row = [Q(0)]*(4*n)
            for block in range(4):
                row[n*block+position+j] = Q((-1)**((freq & block).bit_count()), 2)
            out.append(row)
    return out


def splice(k, m, z, high_sign):
    l = len(z)
    p, r = k+l, m+l
    n = p+r+1
    u, v = basis(p, 0, n), basis(r, p, n)
    plus, minus = list(range(p, len(u))), list(range(r, len(v)))
    rng.shuffle(plus)
    rng.shuffle(minus)
    high = [(u[i], v[j], high_sign*Q(1, 4)) for i, j in zip(plus, minus)]
    low = [(u[k+j], v[m+j], z[j]) for j in range(l)]

    def build(items):
        t = [[Q(0)]*(4*n) for _ in range(4*n)]
        for a, b, d in items:
            for i, x in enumerate(a):
                if x:
                    t[i] = add(t[i], b, d*x)
        return t

    matrix, h = build(low + high), build(high)
    alpha_cost = Q(0)
    visible = Q(0)
    residuals, screens = [], []
    f = [Q(rng.randint(-3, 3), 4) for _ in range(4*n)]
    fz = image(f, matrix)
    for block in range(2):
        keep = [n*block+j for j in range(p)]
        test = [n*block+p+j for j in range(r)]
        outside = set(range(4*n)) - set(keep+test)
        g = [[matrix[i][j] for j in test]+[a[i] for a in u[:k]] for i in keep]
        g += [[b[j] for j in test]+[0]*k for b in v[:m]]
        y = [fz[j] for j in test] + [dot(f, a) for a in u[:k]]
        x = solve(g, y)
        alpha_cost += norm(x[:p])
        err = f[:]
        for i, c in zip(keep, x[:p], strict=True):
            err[i] -= c
        check("kernel eliminated", all(dot(err, a) == 0 for a in u[:k]))
        rem = image(err, matrix)
        for c, b in zip(x[p:], v[:m], strict=True):
            rem = add(rem, b, -c)
        check("anchor eliminated", all(rem[j] == 0 for j in test))
        check("minus kernel", norm(rem) == norm(image(err, matrix))+norm(x[p:]))
        visible += sum(rem[j]**2 for j in outside)
        residuals.append(rem)
        screens.append(outside)
    check("patch cover", screens[0] | screens[1] == set(range(4*n)))
    both = screens[0] & screens[1]
    third = set(range(2*n+p, 2*n+p+r))
    check("common measurement", third <= both)
    delta = add(residuals[0], residuals[1], -1)
    low_diff = [dot(delta, a) for a in v[:r]]
    high_diff = norm(delta)-norm(low_diff)
    check("common cancellation", 0 <= high_diff <= alpha_cost/8)
    check("third detection", norm(low_diff) <= 8*(sum(delta[j]**2 for j in third)+high_diff))
    check("splice", norm(residuals[0]) <= 36*(visible+alpha_cost))
    low_read = sum(dot(f, a)**2 for a in u[:p])
    check("restored low", low_read <= 2*alpha_cost+2*norm(residuals[0]))
    check("restored high", norm(image(f, h)) <= alpha_cost/8+2*norm(residuals[0]))
    check("combined", low_read+norm(image(f, h)) <= 150*(visible+alpha_cost))


def masks():
    # Orthogonal rows in the coordinate representation. The masks and the
    # bilinear observation have no prescribed relation to height order.
    m = [[5, -3, 1], [-2, 7, -5], [9, -3, 6]]
    a, b = [2, 4, 1], [1, 3, 5]
    x, y = [1, -2, 3], [-2, 0, 3]
    a0 = [[a[k]*(int(k == i)-x[i]) for k in range(3)] for i in range(3)]
    b0 = [[b[k]*(int(k == i)-y[i]) for k in range(3)] for i in range(3)]
    obs = [[dot(image(ai, m), bj) for bj in b0] for ai in a0]
    uv = [(i, j) for i in range(3) for j in range(3)]
    direct = [m[i][j] for i, j in uv]
    dist = [1+abs(i-j) for i, j in uv]
    factor = (1+sum(map(abs, x)))*(1+sum(map(abs, y)))
    for test in product([-1, 1], repeat=9):
        d = dict(zip(uv, test, strict=True))
        z = [sum(d[i, j]*a0[i][s]*b0[j][t] for i, j in uv) for s, t in uv]
        check("synthesis", dot(z, direct) == sum(d[i, j]*obs[i][j] for i, j in uv))
        check("adjusted coefficient", all(abs(v) <= factor*a[i]*b[j]
                                          for v, (i, j) in zip(z, uv, strict=True)))
        check("adjusted norm", norm(z) <= factor**2*norm(a)*norm(b))
        cost = sum(Q(v, r)**2 for v, r in zip(z, dist, strict=True))
        envelope = sum((v*r)**2 for v, r in zip(direct, dist, strict=True))
        check("weighted pairing", dot(z, direct)**2 <= cost*envelope)
    for i, j in uv:
        keep = sum(abs(m[k][l]) for k, l in uv if k != i and l != j)
        rows = sum(abs(sum(row)) for row in m)
        cols = sum(abs(sum(col)) for col in zip(*m))
        check("deleted cross", sum(map(abs, direct)) <= 4*keep+2*rows+2*cols)


def shells():
    # A shell of total cost t^-2 shows a uniform endpoint sum must
    # still allow a logarithm. Below the endpoint it can grow by a power.
    for levels in range(1, 61):
        rates = [2**i for i in range(levels)]
        prices = [a*a for a in rates]
        check("endpoint", sum(Q(p, r**2) for p, r in zip(prices, rates)) == levels)
        check("above", sum(Q(p, r**3) for p, r in zip(prices, rates)) < 2)
        check("below", sum(Q(p, r) for p, r in zip(prices, rates)) == 2**levels-1)
        for j, r in enumerate(rates):
            check("cumulative shell", 3*sum(prices[:j+1]) <= 4*r*r)
    # This tests the two polynomial rescalings in the marked recursion.
    for ratio in (3, 7, 27):
        for step in range(1, 7):
            for width in range(1, 11):
                a = Q(1, ratio**step)
                h = Q(1, ratio**width)
                for j in range(2, 9):
                    if a >= h:
                        check("coarse extraction", a**(j-4)*(1+a/h)**j <= (2/h)**j)
                    else:
                        # Remove the fine exponential by the j-th Taylor term.
                        check("fine extraction", a**(j-4)*(1+a/h)**j*(a/h)**j <= (2/h)**j)
                    check("joined recursion", a**j*(1+a/h)**j*ratio**j <=
                          (ratio*a)**j*(1+ratio*a/h)**j)


def main():
    for k, m in [(0, 0), (1, 1), (2, 0), (0, 2)]:
        for z in [[], [64], [10**70], [128, 128], [10**55, 32], [10**25, 10**20, 256]]:
            for sign in [1, -1]:
                splice(k, m, z, sign)
    masks()
    shells()
    for tag, n in count.items():
        print(tag, n)
    print("PASS", sum(count.values()), "exact splice, mask and shell checks")


if __name__ == "__main__":
    main()
