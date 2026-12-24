"""Finite exact checks for the unaugmented hard integral. Python 3, standard library."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod
from random import Random


counts = Counter()
rng = Random(20261224)


def check(label, claim):
    if not claim:
        raise AssertionError(label)
    counts[label] += 1


def mat(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def eye(n):
    return mat(n, n, lambda i, j: int(i == j))


def tr(a):
    return [list(row) for row in zip(*a)]


def sc(x, a):
    return [[x*y for y in row] for row in a]


def add(a, *rest):
    for b in rest:
        a = [[x+y for x, y in zip(row, col)] for row, col in zip(a, b)]
    return a


def sub(a, b):
    return add(a, sc(-1, b))


def mul(a, *rest):
    for b in rest:
        bt = tr(b)
        a = [[sum(x*y for x, y in zip(r, c)) for c in bt] for r in a]
    return a


def inv(a):
    n = len(a)
    w = [[Q(x) for x in row+unit] for row, unit in zip(a, eye(n))]
    for i in range(n):
        j = next(j for j in range(i, n) if w[j][i])
        w[i], w[j] = w[j], w[i]
        w[i] = [x/w[i][i] for x in w[i]]
        for j in range(n):
            if j != i:
                w[j] = [x-w[j][i]*y for x, y in zip(w[j], w[i])]
    return [row[n:] for row in w]


def sign(order):
    return (-1)**sum(i > j for i, j in combinations(order, 2))


def det(a):
    return sum(sign(p)*prod(a[i][j] for i, j in enumerate(p))
               for p in permutations(range(len(a))))


def pfaffian(a):
    @cache
    def value(indices):
        if not indices:
            return 1
        u, rest = indices[0], indices[1:]
        return sum((-1)**j*a[u][v]*value(rest[:j]+rest[j+1:])
                   for j, v in enumerate(rest))
    return value


def minors():
    raw = mat(8, 8, lambda i, j: rng.randrange(-8, 9))
    a = sub(raw, tr(raw))
    pf = pfaffian(a)
    for n in range(1, 6):
        for _ in range(65):
            u = tuple(rng.sample(range(8), n))
            v = tuple(rng.sample(range(8), n))
            if rng.randrange(4) == 0:
                v = (v[-1],)*n
            both = u+v
            left = det(mat(n, n, lambda i, j: a[u[i]][v[j]]))
            coeff = 0
            for bits in product((0, 1), repeat=2*n):
                take = tuple(i for i, bit in enumerate(bits) if bit)
                b = tuple(i for i in range(n) if not bits[i])
                c = tuple(i for i in range(n, 2*n) if not bits[i])
                if len(b) % 2 or len(c) % 2:
                    continue
                val = prod(pf(tuple(both[j] for j in t)) for t in (take, b, c))
                coeff += sign(take+b+c)*(-1)**((len(b)+len(c))//2)*val
            check("three principal Pfaffians", left*(-1)**(n*(n-1)//2) == coeff)
            if set(u) & set(v) and left:
                check("overlapping lists", pf(both) == 0)


def inverse_and_swaps():
    for n in range(2, 6):
        for _ in range(9):
            def sample():
                return add(sc(n*6, eye(n)), mat(n, n, lambda i, j: rng.randint(-3, 3)))

            a, b, c, d = sample(), sample(), sample(), sample()
            u, v, w = sub(b, a), sub(c, a), add(d, a, sc(-1, b), sc(-1, c))
            cross = sub(w, mul(u, inv(a), v))
            check("noncommuting corners", cross == sub(d, mul(b, inv(a), c)))
            ratio = add(eye(n), mul(inv(b), cross, inv(c), a))
            check("log ratio", det(ratio)*det(b)*det(c) == det(d)*det(a))
            if n > 2:
                wrong = add(eye(n), mul(inv(b), cross, a, inv(c)))
                check("reversed order rejected", det(ratio) != det(wrong))
            i = eye(n)[::2]
            mass = Q(1, rng.choice((3, 9, 27)))
            g = inv(add(a, sc(mass, mul(tr(i), i))))
            z = mat(n, len(i), lambda j, k: Q(rng.randrange(-9, 10), 177))
            e = sub(mul(a, z), tr(i))
            t = inv(add(eye(len(i)), sc(mass, mul(i, g, e))))
            rhs = add(g, sc(mass, mul(sub(z, mul(g, e)), t, i, g)))
            check("right inverse", mul(a, rhs) == eye(n))
            wrong = add(g, sc(mass, mul(add(z, mul(g, e)), t, i, g)))
            check("residual sign rejected", mul(a, wrong) != eye(n))
            # Check a regularized local least squares witness before the norm bound.
            x = mat(n, n-1, lambda j, k: a[j][k])
            y = [[int(j == n-1)] for j in range(n)]
            v = mul(inv(add(mul(tr(x), x), sc(mass**2, eye(n-1)))), tr(x), y)
            z = sub(y, mul(x, v))
            check("dual residual", mul(tr(x), z) == sc(mass**2, v))
            check("dual overlap", mul(tr(y), z) ==
                  add(mul(tr(z), z), sc(mass**2, mul(tr(v), v))))


def geometry():
    for b in (3, 9, 27):
        def word(pos):
            h, path = b, []
            while h > 1:
                h //= 3
                for mu in range(4):
                    path.extend([mu]*(h*((pos[mu]//h) % 3)))
            return path

        def verify(x, mu):
            nxt = list(x)
            nxt[mu] = (x[mu]+1) % b
            first = word(x)+[mu]
            crosses = nxt[mu] == 0
            last = ([mu]*b if crosses else [])+word(nxt)
            check("word counts", sorted(first) == sorted(last))
            if crosses:
                check("transverse digit order", [j for j in first if j != mu] ==
                      [j for j in last if j != mu])
            check("ray correction", sum(t == mu for t in first) <= b)
            return first == last

        trial = product(range(b), repeat=4) if b < 27 else (
            tuple(rng.randrange(b) for j in range(4)) for _ in range(350))
        fixed = sum(verify(x, mu) for x in trial for mu in range(4))
        if b < 27:
            check("tree and solved rows", fixed == b**4+3)
            # Uniform motion outside the first straight ray. Compute its curl on
            # the cell-periodic field directly, including crossing plaquettes.
            def speed(x):
                return int(any(x[1:]))

            moved = energy = 0
            for x in product(range(b), repeat=4):
                moved += speed(x)
                for j in range(1, 4):
                    y = list(x)
                    y[j] = (x[j]+1) % b
                    energy += (speed(x)-speed(y))**2
            check("moved hops", moved == b**4-b)
            check("curl of the removed ray", energy == 6*b)
            t = Q(2, b-1)
            check("thermal zero symbol", (1+t)/t*Q(moved, b**4)
                  == Q(b+1, 2)*(1-Q(1, b**3)))


def stiffness():
    # A 3^4 fine cube with each of the 15 nontrivial sign twists. Invert
    # the scalar Laplacian by its annihilating polynomial, without Fourier
    # eigenvectors, then compare with the separate projected alias calculation.
    sites = list(product(range(3), repeat=4))
    num = {x: i for i, x in enumerate(sites)}
    axes = range(4)
    for phase in product((1, -1), repeat=4):
        neg = [i for i in axes if phase[i] < 0]
        if not neg:
            continue
        edges = {}
        for x in sites:
            for mu in axes:
                for step in (-1, 1):
                    y = list(x)
                    y[mu] += step
                    sig = 1 if 0 <= y[mu] < 3 else phase[mu]
                    y[mu] %= 3
                    edges[num[x], mu, step] = num[tuple(y)], sig

        def gradient(w, mu, step):
            return [w[j]*s-w[i] for i in range(81)
                    for j, s in [edges[i, mu, step]]]

        def lap(w):
            return [-sum(row) for row in zip(*(gradient(w, mu, step)
                        for mu in axes for step in (-1, 1)))]

        def ray(x, mu):
            return all(x[j] == 0 for j in axes if j != mu)

        # Fine eigenvalues per axis are (0,3,3) or (4,1,1).
        spectrum = [(0, 3, 3) if e == 1 else (4, 1, 1) for e in phase]
        eigen = sorted(set(map(sum, product(*spectrum))))
        g = []
        for mu in axes:
            value = sum(Q((9 if mode[mu] == 0 else 0) if phase[mu] == 1
                          else (1 if mode[mu] == 4 else 4), sum(mode))
                        for mode in product(*spectrum))
            g.append(value/81)
        for axis in axes:
            if axis == neg[0]:
                continue
            force = [int(j == axis)-int(axis in neg and j == neg[0]) for j in axes]
            a = []
            for mu in axes:
                f = [force[mu]*int(ray(x, mu)) for x in sites]
                residual, solution, den = f[:], [0]*81, 1
                for lam in eigen:
                    solution = [lam*x+y for x, y in zip(solution, residual)]
                    residual = [lam*x-y for x, y in zip(residual, lap(residual))]
                    den *= lam
                check("annihilating polynomial", not any(residual))
                check("fine Laplacian", lap(solution) == [den*x for x in f])
                check("alias coefficient", sum(v for v, x in zip(solution, sites)
                      if ray(x, mu)) == den*g[mu]*force[mu])
                a.append(solution)
            check("transverse force", not any(map(sum, zip(*(
                  gradient(a[mu], mu, -1) for mu in axes)))))
            curl2 = sum((u-v)**2 for mu, nu in combinations(axes, 2)
                        for u, v in zip(gradient(a[mu], nu, 1), gradient(a[nu], mu, 1)))
            check("constrained energy", curl2 == den**2*sum(
                  g[j]*force[j]**2 for j in axes))
            check("wrong alias normalization rejected", curl2 != 81*den**2*sum(
                  g[j]*force[j]**2 for j in axes))


def powers():
    for r in range(2, 101):
        L = 144*(r-1)-80
        check("linear reserve", L-(144*(r-2)-80 if r > 2 else 0) >= 50)
        check("remainder", 10*(2*r+3)+54-L <= 60)
        for k in (0, 1, 2):
            total = r+5*k+144*(r+k-1)-80+32*(2*r+k-1)
            check("width counts", total <= 209*r+106)
            check("small order exponent", 1-r+Q(total, 320000) <= -Q(r, 8))
        for q in range(2, 2*r+3):
            for m in range(1, min(q, (q+r-1)//2)+1):
                delta = 54+5*q+144*(q-m)-80*(m-1)
                check("partition reserve", delta <= (-16 if m == q else 208*(q-m)))
    for r in range(16, 4001):
        check("growing degree", 4+Q(1, 1000)-Q(4851, 10000)*(r-2)
              + Q(9, 1000)*(2*r+1) <= -Q(r, 8))
    for k, p, q in [(1, Q(9, 4), Q(17, 8)), (2, Q(9, 8), Q(17, 16))]:
        check("moment gap", 1/q-1/p > Q(1, 64))
        check("quadratic zero", 2-k*p == -Q(1, 4))
    check("Hessian exponent", Q(106, 1000)-Q(1, 4) == -Q(18, 125))
    check("trace exponent", 112+32 < 250)


if __name__ == "__main__":
    minors()
    inverse_and_swaps()
    geometry()
    stiffness()
    powers()
    print(dict(sorted(counts.items())))
    print(f"PASS {sum(counts.values()):,} finite exact assertions")
