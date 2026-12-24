"""Exact finite tests for the first hard integral. Use python3 -I -B -W error."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import factorial


counts = Counter()


def test(label, claim):
    if not claim:
        raise AssertionError(label)
    counts[label] += 1


def geometry():
    # The linearized interchanges including noncommuting transports.
    def push(word, letter):
        return word[:-1] if word and word[-1] == -letter else word + (letter,)

    def path(start, axes):
        pos, prefix, tangent = list(start), (), Counter()
        for mu in axes:
            inner = pos[mu] % 3
            local = [i % 3 for i in pos]
            edge = tuple(pos), mu
            free = any(local[mu+1:]) if inner < 2 else sum(local) != 2
            if free:
                tangent[(edge, prefix)] += 1
            if inner == 2:
                # A free-group letter for this direction and start cell.
                key = 1 + mu + 4 * sum((p // 3) * 3**j for j, p in enumerate(pos))
                prefix = push(prefix, key)
            pos[mu] += 1
        return prefix, tangent

    def diff(first, second):
        out = first.copy()
        out.subtract(second)
        return +out, -out

    weights, rows, total = Counter(), 0, 0
    for r in product(range(3), repeat=4):
        for mu in range(4):
            a = [j for j, n in enumerate(r) for _ in range(n)] + [mu]
            b = sorted(a)
            if r[mu] == 2:
                b = [mu]*3 + [i for i in b if i != mu]
            p1, t1 = path([0]*4, a)
            p2, t2 = path([0]*4, b)
            test("edge words", p1 == p2 and not t2)
            faces, reconstructed = [], Counter()
            for j, goal in enumerate(b):
                k = a.index(goal, j)
                while k > j:
                    u, v = a[k-1:k+1]
                    base = [a[:k-1].count(i) for i in range(4)]
                    test("edge words", max(base) < 3 and u != v)
                    test("single crossing", not (base[u] == base[v] == 2))
                    puv, tuv = path(base, [u, v])
                    pvu, tvu = path(base, [v, u])
                    pref = path([0]*4, a[:k-1])[0]
                    test("single crossing", puv == pvu and pref == ())
                    reconstructed.update(tuv)
                    reconstructed.subtract(tvu)
                    faces.append((tuple(base), *sorted((u, v))))
                    a[k-1], a[k] = v, u
                    k -= 1
            test("edge words", a == b and diff(reconstructed, t1) == (Counter(), Counter()))
            if faces:
                test("edge words", t1 == Counter({((r, mu), ()): 1}))
                rows += 1
                total += len(faces)
                for f in faces:
                    weights[f] += len(faces)
            else:
                test("edge words", not t1)
    test("curl constants", (rows, total, sum(weights.values()), max(weights.values()))
         == (240, 972, 6480, 192))
    test("curl constants", [max(v for k, v in weights.items() if k[1:] == dirs)
                            for dirs in combinations(range(4), 2)] ==
         [180, 168, 192, 84, 84, 36])
    for u, v in combinations(range(4), 2):
        test("coarse stiffness", sum(r[u] == r[v] == 2 for r in
             product(range(3), repeat=4)) == 9)
    for a, b in product(range(101), repeat=2):
        # (a+sqrt(4608)b)^2 <= 4609(a^2+b^2), rational form.
        test("coarse stiffness", (4608*a*a+b*b)**2 >= 4*4608*(a*b)**2)
    test("curl constants", 1-Q(1, 192*24) == Q(4607, 4608))
    # Threshold power and list entropy. Endpoints bound every permitted eta.
    for eta in [Q(0), Q(1, 4)]:
        test("mask powers", 1-(4+eta/2)/20 > Q(3, 4) > Q(2, 3) > Q(4, 20))


def swaps():
    # Nonadjacent sites have a real interaction through a product of signs.
    # We telescope the positive weight multiplicatively, symmetrizing by
    # multiplying the factor at s and -s, so that all weights stay rational.
    n = 4
    loc = (0, 6, 3, 1)
    states = list(product((-1, 1), repeat=n))

    def z(s):
        a, b, c, d = s
        return 37 + a - c + 2*b*d + 3*a*b*c*d + a*b*d - 4*c*d + 3*a*d

    def flip(s, indices):
        return tuple(-v if i in indices else v for i, v in enumerate(s))

    def telescope(s):
        out = {}
        for i in range(n):
            fixed = [1]*n

            def ratio():
                first = z(fixed)
                fixed[i] = s[i]
                second = z(fixed)
                fixed[i] = 1
                return Q(second, first)

            last = ratio()
            out[(i,)] = last
            order = sorted(range(i), key=lambda j: abs(loc[j]-loc[i]))
            for k, j in enumerate(order):
                fixed[j] = s[j]
                nxt = ratio()
                out[(i, *order[:k+1])] = nxt / last
                last = nxt
        return out

    raw = {s: telescope(s) for s in states}
    weights = {s: {h: f*raw[flip(s, range(n))][h] for h, f in raw[s].items()}
               for s in states}
    allplus = (1,)*n
    edges = [h for h in weights[allplus] if len(h) > 1]
    floors = {h: min(w[h] for w in weights.values()) for h in weights[allplus]}
    u = {s: [weights[s][h]/floors[h]-1 for h in edges] for s in states}
    for s in states:
        test("swap telescope", z(s)*z(flip(s, range(n))) ==
             z(allplus)**2 * multiply(weights[s].values()))
        test("swap telescope", all(v >= 0 for v in u[s]))
        for h, f in weights[s].items():
            test("even factors", f == weights[flip(s, h)][h])
            for i in set(range(n))-set(h):
                test("even factors", f == weights[flip(s, (i,))][h])
    test("even factors", any(len(h) > 2 and len({w[h] for w in weights.values()}) > 1
                             for h in edges))

    def components(active):
        blocks = [{i} for i in range(n)]
        for k in active:
            h = set(edges[k])
            merged = set.union(*(b for b in blocks if b & h))
            blocks = [b for b in blocks if not b & h] + [merged]
        return blocks

    f = lambda s: s[0]+s[0]*s[1]*s[3]
    g = lambda s: s[2]-2*s[3]
    oscillations = lambda h: [max(abs(h(s)-h(flip(s, [i]))) for s in states)
                              for i in range(n)]
    lf, lg = oscillations(f), oscillations(g)
    totals = Counter()
    for mask in range(1 << len(edges)):
        active = [k for k in range(len(edges)) if mask >> k & 1]
        b = components(active)
        w = {s: multiply(u[s][k] for k in active) for s in states}
        for s in states:
            totals[s] += w[s]
            for ids in b:
                test("active flips", w[s] == w[flip(s, ids)])
        mass = sum(w.values())
        test("flip covariance", sum(w[s]*f(s) for s in states) == 0)
        test("flip covariance", sum(w[s]*g(s) for s in states) == 0)
        test("flip covariance", abs(sum(w[s]*f(s)*g(s) for s in states)) <=
             mass*sum(sum(lf[i] for i in ids)*sum(lg[i] for i in ids) for ids in b))
    for s in states:
        test("active marginals", totals[s] == multiply(1+v for v in u[s]))
    # A dominating Bernoulli mark cannot be frozen while using active flips.
    # Two signs, raw even factor 1+u with u=1 at equal signs, zero otherwise.
    # Active probability u/(1+u), upper probability 1/2, common uniform.
    def inactive_and_dominated(s, t):
        mark = int(s == t)
        return (1+mark)*(Q(1, 2)-Q(mark, 1+mark))
    test("negative control", inactive_and_dominated(1, 1) != inactive_and_dominated(-1, 1))
    test("negative control", 2*(1-Q(1, 2)) == 1*(1-Q(0)))


def multiply(items):
    value = 1
    for v in items:
        value *= v
    return value

@cache
def partitions(items):
    if not items:
        return ((),)
    i, tail = items[0], items[1:]
    return tuple(result for p in partitions(tail)
                 for result in [((i,),)+p] + [p[:k]+((i,)+p[k],)+p[k+1:]
                                             for k in range(len(p))])


def cumulants():
    # A rational finite law on three atoms, with centered Y and repeated labels.
    mass = (Q(1, 6), Q(1, 3), Q(1, 2))
    rows = ((-5, 1, 1), (2, -1, 3), (-4, 3, 0), (1, 1, -2))
    assert sum(x*y for x, y in zip(mass, rows[0])) == 0

    @cache
    def moment(ids):
        return sum(mass[i]*multiply(rows[j][i] for j in ids) for i in range(3))

    @cache
    def cum(groups):
        return sum((-1)**(len(p)-1) * factorial(len(p)-1) *
                   multiply(moment(tuple(sorted(j for i in b for j in groups[i])))
                            for b in p) for p in partitions(tuple(range(len(groups)))))

    for q in range(1, 7):
        for r in range(2, min(8-q, 5)+1):
            rest = tuple((j % 3 + 1,) for j in range(r-1))
            grouped = ((0,)*q,) + rest
            split = ((0,),)*q + rest
            expanded = Q(0)
            for part in partitions(tuple(range(len(split)))):
                if any(min(b) >= q for b in part):
                    continue
                term = multiply(cum(tuple(split[i] for i in b)) for b in part)
                expanded += term
                if term:
                    test("split counts", len(part) <= q and all(len(b) >= 2 for b in part))
                    test("split counts", sum(len(b)-1 for b in part) >= r-1)
                    if len(part) == q:
                        test("leading assignments",
                             all(sum(i < q for i in b) == 1 for b in part))
            test("split identity", expanded == cum(grouped))

    # Independent formal Laplace calculation in t=beta^(-1/2).
    # S=x^2/2 + g*x^3/6 + h*x^4/24, x=t*y, standard real Gaussian y.
    cutoff = 14

    def mul(a, b):
        return tuple(sum(a[j]*b[k-j] for j in range(k+1)) for k in range(cutoff+1))

    for g, h in [(2, 5), (-3, 7), (0, 2)]:
        @cache
        def raw(n):
            def coeff(k):
                if k < n or k % 2:
                    return Q(0)
                value = 0
                for b in range((k-n)//2+1):
                    a = k-n-2*b
                    degree = n+3*a+4*b
                    gaussian = multiply(range(1, degree, 2))
                    value += (Q(-g, 6)**a*Q(-h, 24)**b*gaussian /
                              (factorial(a)*factorial(b)))
                return value
            return tuple(coeff(k) for k in range(cutoff+1))

        @cache
        def normalized(n):
            den, out = raw(0), []
            for k in range(cutoff+1):
                out.append(raw(n)[k]-sum(out[j]*den[k-j] for j in range(k)))
            return tuple(out)

        @cache
        def connected(ds):
            out = list(normalized(sum(ds)))
            for k in range(1, len(ds)):
                for group in combinations(range(1, len(ds)), k-1):
                    other = sum(ds[j] for j in range(1, len(ds)) if j not in group)
                    term = mul(connected((ds[0],)+tuple(ds[j] for j in group)),
                               normalized(other))
                    out = [a-b for a, b in zip(out, term)]
            return tuple(out)

        @cache
        def tree(ds):
            if len(ds) == 1:
                return int(ds[0] == 0)
            return factorial(ds[0])*sum(
                multiply(response(tuple(ds[j] for j in b)) for b in part)
                for part in partitions(tuple(range(1, len(ds)))) if len(part) == ds[0])

        @cache
        def response(ds):
            return sum(d*tree((d-1,)+ds[:k]+ds[k+1:])
                       for k, d in enumerate(ds) if d) - sum(
                {2: g, 3: h}[len(p)] *
                multiply(response(tuple(ds[j] for j in b)) for b in p)
                for p in partitions(tuple(range(len(ds)))) if len(p) in (2, 3))

        for r in range(2, 8):
            for d in (1, 2, 3, 4):
                ds = (d,)+(1,)*(r-1)
                computed = connected(ds)
                test("Laplace powers", all(x == 0 for x in computed[:2*r-2]))
                test("Laplace trees", computed[2*r-2] == tree(ds) == tree(ds[::-1]))
                for k in range(cutoff-1):
                    # Both sides of the inserted-derivative identity, no factors dropped.
                    lhs = (connected((1,)+ds)[k+2]+Q(g, 2)*connected((2,)+ds)[k+2]
                           +Q(h, 6)*connected((3,)+ds)[k+2])
                    rhs = sum(power*connected((power-1,)+ds[:j]+ds[j+1:])[k]
                              for j, power in enumerate(ds))
                    test("ordered IBP", lhs == rhs)
        test("negative control", tree((1, 1, 1, 1)) == 3*g*g-h)
        test("negative control", tree((1, 1, 1, 1)) != 3*g*g+h)


def integer_powers():
    # Four times the saving, when t is a quarter-integer.
    for order in range(2, 20):
        for q in range(2, 14):
            for sizes in parts_of(order-1+q, q):
                for t in range(0, 35, 3):
                    cost = sum(min(4*(s-1), 2*s+t) for s in sizes)
                    test("power iteration", cost >= min(4*(order-1), 2*order+t+2))


@cache
def parts_of(n, q, low=2):
    if n == 0:
        return ((),)
    if n < low or q == 0:
        return ()
    return tuple((k,)+p for k in range(low, n+1) for p in parts_of(n-k, q-1, k))

def axial():
    # Two actual spin charge blocks. Mixture of indices +4, 0 and -4.
    n = 8
    chir = (1, 1, -1, -1)*2
    charge = tuple(tuple(-chir[i]*(-1)**(i % 2) if j == (i ^ 1) else 0
                          for j in range(n)) for i in range(n))
    one = {0: Q(1)}

    def add(*terms):
        out = Counter()
        for term in terms:
            out.update(term)
        return {k: v for k, v in out.items() if v}

    def scale(a, f):
        return {k: a*v for k, v in f.items() if a*v}

    def mul(a, b):
        out = Counter()
        for i, s in a.items():
            for j, t in b.items():
                if i & j:
                    continue
                odd = sum((j & ((1 << l)-1)).bit_count() for l in range(n) if i >> l & 1)
                out[i | j] += (-1)**odd*s*t
        return {k: v for k, v in out.items() if v}

    def series(f, coeff):
        term, out = one, {}
        for k in range(n//2+1):
            out = add(out, scale(coeff(k), term))
            term = mul(term, f)
        return out

    def deriv(i, f):
        return {k ^ (1 << i): (-1)**(k & ((1 << i)-1)).bit_count()*v
                for k, v in f.items() if k >> i & 1}

    def trans(f):
        return {k: sum(s for i, s in enumerate(chir) if k >> i & 1)*v
                for k, v in f.items()}

    def contract(f, g=None):
        return add(*(scale(-chir[i]*charge[i][j],
                           deriv(i, deriv(j, f)) if g is None
                           else mul(deriv(i, f), deriv(j, g)))
                     for i in range(n) for j in range(n) if charge[i][j]))

    def matrix(blocks):
        # Each neutral block has d^2+r^2=d, off-diagonal r and -r.
        a = [[Q(0)]*n for i in range(n)]
        for b, (d, h, r) in enumerate(blocks):
            for i in range(2):
                k = 4*b+i
                a[k][k], a[k+2][k+2] = d, h
                a[k][k+2], a[k+2][k] = r, -r
        return a

    laws = [(Q(2, 11), [(0, 1, 0)]*2), (Q(3, 11), [(1, 0, 0)]*2),
            (Q(5, 11), [(Q(4, 5), Q(4, 5), Q(2, 5)), (0, 0, 0)]),
            (Q(1, 11), [(Q(1, 2), Q(1, 2), Q(-1, 2))]*2)]
    h, index, pairs = {}, {}, {}
    for w, blocks in laws:
        a = matrix(blocks)
        nu = -sum(chir[i]*a[i][i] for i in range(n))
        for i, j in product(range(n), repeat=2):
            test("circle", 2*sum(a[i][k]*chir[k]*a[k][j] for k in range(n)) ==
                 (chir[i]+chir[j])*a[i][j])
        q = {(1 << i) | (1 << j): sum(charge[i][k]*a[k][j] for k in range(n))
             for i, j in combinations(range(n), 2)}
        expq = series(q, lambda k: Q(1, factorial(k)))
        test("axial", not add(contract(expq), trans(expq), scale(nu, expq)))
        h = add(h, scale(w, expq))
        index = add(index, scale(w*nu, expq))
        pairs = add(pairs, scale(w, q))
    positive = add(h, scale(-1, one))
    logh = series(positive, lambda k: Q((-1)**(k+1), k) if k else Q(0))
    inverse = series(positive, lambda k: (-1)**k)
    left = add(contract(logh), trans(logh), contract(logh, logh))
    rhs = mul(index, inverse)
    test("axial", mul(h, inverse) == one and not add(left, rhs))
    test("negative control", any(k > 0 for k in rhs) and index.get(0) != 0)
    test("negative control", bool(add(left, {0: index[0]})))
    test("negative control", bool(add(contract(logh), trans(logh), rhs)))
    fourth = {k: v for k, v in logh.items() if k.bit_count() == 4}
    expected = add({k: v for k, v in h.items() if k.bit_count() == 4},
                   scale(Q(-1, 2), mul(pairs, pairs)))
    test("axial", fourth == expected and bool(fourth))
    for label in range(1 << n):
        test("axial components", left.get(label, 0) == -rhs.get(label, 0))
    for i, j, k, l in combinations(range(n), 4):
        def b(x, y):
            return h.get((1 << x) | (1 << y), 0)
        slot = (1 << i) | (1 << j) | (1 << k) | (1 << l)
        test("quartic sign", fourth.get(slot, 0) ==
             h.get(slot, 0)-b(i, j)*b(k, l)+b(i, k)*b(j, l)-b(i, l)*b(j, k))


def signal():
    # Cliff.lean gammaOp 0 and 3. Both exchange the two grading spaces.
    # Keep real and imaginary coefficients separately to use exact rationals.
    chir = (1, 1, -1, -1)
    R = ((0, -2, 0), (2, 0, 0), (0, 0, 0))
    for i, j, u, v in product(range(4), range(4), range(3), range(3)):
        gamma1 = (0, -chir[i]*int(j == (i ^ 3)))
        gamma4 = (int(j == (i ^ 2)), 0)
        forward, backward = Q(R[u][v], 81), Q(R[v][u], 81)
        for gamma in (gamma1, gamma4):
            for component, gam in enumerate(gamma):
                lap = int(i == j and component == 0)*(forward+backward)/2
                dot_h = chir[i]*(gam*(forward-backward)/2-lap)
                divided_difference = int(chir[i] != chir[j])
                dot_d = chir[i]*dot_h*divided_difference/2
                test("homogeneous hop", 2*dot_d == gam*forward)
    # Direct finite-cell projection with a single selected edge.
    for u, v in product(range(3), repeat=2):
        projection = sum(Q(1, 9)*R[u][v]*Q(1, 9)
                         for r in product(range(3), repeat=4) if r == (1, 1, 0, 0))
        test("homogeneous hop", projection == Q(R[u][v], 81))
    test("negative control", 2*Q(1, 9)**2 != 2*Q(1, 81)**2)


if __name__ == "__main__":
    geometry()
    swaps()
    cumulants()
    integer_powers()
    axial()
    signal()
    for label, value in counts.items():
        print(label, value)
    print("PASS", sum(counts.values()), "exact finite assertions")
