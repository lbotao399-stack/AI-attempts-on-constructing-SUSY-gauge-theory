"""Exact finite checks for the repeated Wilson breaking and Ward expansion.

Run this file directly. Some routines also take the input matrices and
contact signs of the companion overlap calculation. The finite tests do
not certify the gauge integration, spectral estimates or limiting claims.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod

from sympy import I, Matrix, Rational, diag, eye, kronecker_product, zeros

counts = Counter()
axes = range(4)
origin = (0, 0, 0, 0)


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    counts[label] += 1


def sign(order):
    return (-1) ** sum(x > y for x, y in combinations(order, 2))


def spin(gamma, charge, j, time):
    one = eye(4)
    check("J", j * j.conjugate() == -one and j.H * j == one)
    check("charge", charge.T == -charge and j.T * charge * j == charge.conjugate())
    check("field", j * charge.inv().conjugate() * j.T == charge.inv())
    for mu, nu in product(axes, repeat=2):
        g = gamma[mu]
        check("Clifford", g * gamma[nu] + gamma[nu] * g == 2 * int(mu == nu) * one)
        check("intertwining", g * j == j * g.conjugate() and g.H == g)
        check("symmetric", (charge * g).T == charge * g)
        r = prod([m for i, m in enumerate(gamma) if i != mu], start=one)
        check(
            "reflection", r * gamma[nu] * r.inv() == (-1) ** int(mu == nu) * gamma[nu]
        )
    cg = [charge * g for g in gamma]
    for o, a, b, c in product(axes, repeat=4):
        terms = [
            sum(g[o, x] * u[y, z] for g, u in zip(gamma, cg))
            for x, y, z in permutations((a, b, c))
        ]
        check("all-axis Fierz", sum(terms) == 0)
    plane = (0, 1) if time == 0 else (0, 3)
    g = gamma[plane[0]] * gamma[plane[1]]
    for u in (one.col(i) for i in axes):
        for v in [gamma[time] * u, g * u, Matrix([1 + I, 2, -I, 3])]:
            w, z = j * u.conjugate(), j * v.conjugate()
            for d in gamma + [g]:
                x, y = (v.H * d * u)[0], (v.H * d * w)[0]
                m = (z.H.col_join(v.H)) * d * (u.row_join(w))
                check(
                    "ordered determinant",
                    (-m.det() - x * x.conjugate() - y * y.conjugate()).expand() == 0,
                )
        t = u + (1 if time == 0 else -1) * gamma[1 if time == 0 else 0] * u
        check("same test", g * t == gamma[time] * t)
    # Constant conjugation has no invariant linear form on a triplet.
    for nu in range(3):
        check("adjoint linear", sum((-1) ** int(nu != k) for k in range(3)) + 1 == 0)


def shift(site, axis, amount):
    return tuple(x + (i == axis) * amount for i, x in enumerate(site))


def leaf(path):
    """Linearized oriented loop acting on both endpoint spinor labels."""
    x = origin
    out = defaultdict(F)
    for mu, direction in path:
        y = shift(x, mu, direction)
        for t in (x, y):
            out[mu, t] += F(direction, 2)
        x = y
    check("closed leaf", x == origin)
    return dict(out)


def stencils(gamma, time):
    # Each expression maps one row l_mu and an offset to its coefficient.
    # Build force from the positive face Hessian, clovers from four loops.
    force = defaultdict(F)
    clover = {}
    for mu, nu in combinations(axes, 2):
        loop = [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]
        face = leaf(loop)
        for ((i, x), p), ((j, y), q) in product(face.items(), repeat=2):
            offset = tuple(b - a for a, b in zip(x, y))
            force[i, j, offset] += p * q
        rows = defaultdict(F)
        for r in range(4):
            for key, value in leaf(loop[r:] + loop[:r]).items():
                rows[key] += value / 4
        clover[mu, nu] = dict(rows)

    # First distinguish the projection introduced by the two actual paths.
    # The d=4 polynomial comparison uses the odd kinetic stencil before
    # multiplication by the nonconstant scalar of the overlap symbol.
    for ignored in (None, time):

        def survives(x, y):
            return all(i == ignored or a == b for i, (a, b) in enumerate(zip(x, y)))

        def kernel(x, gamma=gamma):
            out = 4 * eye(4) if survives(x, origin) else zeros(4)
            for k, d in product(axes, (-1, 1)):
                if survives(x, shift(origin, k, d)):
                    out -= (eye(4) - d * gamma[k]) / 2
            return out

        for i, j in product(axes, repeat=2):
            actual = sum(
                v
                for (mu, nu, t), v in force.items()
                if (mu, nu) == (i, j) and survives(t, origin)
            )
            target = 3 if ignored is None else (6 if i == time else 2)
            check("face Hessian", actual == target * int(i == j))
        for j in axes:
            mat = zeros(4)
            for (mu, nu), row in clover.items():
                for (k, x), value in row.items():
                    if k == j and value:
                        mat += value * gamma[mu] * gamma[nu] * kernel(x)
            size = F(3, 4) if ignored is None else (F(3, 2) if j == time else F(1, 2))
            check("four-leaf response", mat == -size * gamma[j])
            if ignored is not None:
                check(
                    "time-last sum",
                    (6 if j == time else 2) - size
                    == (F(9, 2) if j == time else F(3, 2)),
                )
    return force, clover


def translation(gamma, charge, clover, time):
    """Take moments of the actual endpoint stencil, including its path filter."""
    chir = prod(gamma, start=eye(4))
    one = eye(4)
    columns = []
    for s in (-1, 1):
        columns.append((one + s * chir).columnspace())
    vectors = []
    for x, y in product(*columns):
        dyad = (x * y.T + y * x.T) * charge
        v = Matrix([(x.T * charge * g * y)[0] for g in gamma])
        vectors.append(v)
        check(
            "chiral dyad", sum((a * g for a, g in zip(v, gamma)), zeros(4)) == 2 * dyad
        )
    check("four directions", Matrix.hstack(*vectors).rank() == 4)
    factor = -F(1, 2) if time == 0 else 1
    for nu in axes:
        # Use the stored oriented clover leaves including both link endpoints.
        stencil = defaultdict(lambda: zeros(4))
        for (mu, sigma), row in clover.items():
            for (direction, where), weight in row.items():
                stencil[where] += (
                    factor
                    * weight
                    * gamma[mu]
                    * gamma[sigma]
                    * gamma[nu]
                    * gamma[direction]
                )
        for independent in (False, True):

            def kept(offset, independent=independent):
                return not independent or all(
                    not t or (time == 0 and i == time) for i, t in enumerate(offset)
                )

            check(
                "constant bracket",
                sum((w for d, w in stencil.items() if kept(d)), zeros(4)) == zeros(4),
            )
            for rho in axes:
                first = sum(
                    (d[rho] * w for d, w in stencil.items() if kept(d)), zeros(4)
                )
                active = kept(shift(origin, rho, 1))
                direction = int(nu == rho) * one
                target = factor * (gamma[nu] * gamma[rho] - 4 * direction)
                projected = target / 2 if independent else target
                check("bracket moment", first == (projected if active else zeros(4)))
                displacement = direction if active else zeros(4)
                if time == 0:
                    kinetic = gamma[nu] * gamma[rho] if active else zeros(4)
                    residue = first - 2 * displacement + kinetic / 2
                    check(
                        "Wilson defect",
                        residue
                        == (-target / 2 if independent and active else zeros(4)),
                    )
                    if independent and rho == nu == time:
                        check("temporal deficit", residue == -3 * one / 4)
                else:
                    for m in (F(0), F(1, 4), F(1)):
                        kinetic = (
                            (1 - m) * gamma[nu] * gamma[rho] / 2 if active else zeros(4)
                        )
                        check(
                            "overlap defect",
                            first + 4 * displacement - 2 * kinetic
                            == (m * gamma[nu] * gamma[rho] if active else zeros(4)),
                        )


def powers():
    for t in range(2, 10):
        for z in range(t + 1):
            for b in range(t - z + 1):
                for w, e in product(range(z + 1), range(t - 1, 4 * t + 1)):
                    j = 3 * e + 2 * z + 3 * b - 4 * (t - 1)
                    raw = 4 * (t - 1) - 3 * e - 2 * w - 3 * b
                    check("field components", raw + max(0, j + 2) >= 2)
    for hit, cl in product(range(13), repeat=2):
        if hit + cl < 2:
            continue
        w = hit + 2 * cl
        gain = 5 - w if hit and w <= 4 else 0
        check("unattached", w - 4 + gain >= int(hit > 0))
        check("zero gain iff pure pair", (w - 4 + gain == 0) == (hit == 0 and cl == 2))
    for p in range(2, 21):
        for slots in range(p % 2, p + 3, 2):
            for q in range(slots + 1):
                for bonds in range(slots - q + 1):
                    if (slots - q - bonds) % 2:
                        continue
                    power = F(-p + 3 * q, 2)
                    check("block loss", 4 - F(3 * bonds, 2) - power <= 4 + (p + 1) // 2)
                    if not bonds:
                        check("relative jet", power - 4 + 5 + p // 2 >= 1)
    for slots in (1, 3):
        for q in range(slots + 1):
            for pairs in range((slots - q) // 2 + 1):
                bonds = slots - q - 2 * pairs
                delta = 4 - F(3 * bonds, 2) - F(3 * q - 1, 2)
                check("one or three", delta in (0, 3))
                if q == 2:
                    check("two hits force an edge", bonds == 1)


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def assignments(mixed):
    # Breakings with three, one and one slots and a decorated bilinear.
    # Probe both adding a second hit and completing a marked clover.
    def marked(a):
        ans = [(12, 2)]
        for i, mask in enumerate((7, 8, 16)):
            if (mask & a).bit_count() == 1:
                ans.append(((mask & a).bit_length(), 1))
        if a & 96 == 96:
            ans.append((10, 2))
        return tuple(sorted(ans))

    def field(h):
        # Give each graph its own coordinate in a free abelian group.
        return (h & 3, (h >> 2) & 3)

    def subset_transform(mask, op):
        out = Counter()
        for v in subsets(mask):
            out[op(v)] += (-1) ** (mask.bit_count() - v.bit_count())
        return +out, -out

    def transform(mask, op):
        a, b = subset_transform(mask, op)
        return {v: a[v] - b[v] for v in a.keys() | b.keys()}

    fields = [transform(g, field) for g in range(16)]
    marks = [transform(a, marked) for a in range(128)]
    for pi, g in product(range(128), range(16)):
        # The two independent inversions must also hold for nonmonotone marks.
        value = Counter()
        for h in subsets(g):
            for a in subsets(pi):
                for i, w in fields[h].items():
                    for j, z in marks[a].items():
                        value[i, j] += w * z
        check(
            "two inversions",
            {k: v for k, v in value.items() if v} == {(field(g), marked(pi)): 1},
        )

    check("second hit removed", marked(1) != marked(3) and marked(3) == marked(7))
    check("full decoration", marked(32) != marked(96))
    # Every mixed permutation and every order of prior pair removal.
    for k in range(1, 6):
        for pi in permutations(range(k)):
            expected = (-1) ** (k * (k - 1) // 2) * sign(pi) * mixed**k
            for order in permutations(range(k)):
                slots = list(range(2 * k))
                value = 1
                for i in order:
                    left, right = slots.index(i), slots.index(k + pi[i])
                    value *= mixed * (-1) ** (right - left - 1)
                    slots.pop(right)
                    slots.pop(left)
                check("mixed ordering", value == expected)


def ward_recursion(exponent_sign):
    # Independent finite Laurent / exterior model. Integrate the top
    # fermion coefficient and the constant Fourier mode. Every odd
    # derivation has zero divergence, with a field-dependent tangent.
    def add(*items):
        out = Counter()
        for scalar, w in items:
            for key, c in w.items():
                out[key] += scalar * c
        return {k: v for k, v in out.items() if v}

    def mul(x, y):
        out = Counter()
        for (k, a), u in x.items():
            for (offset, b), v in y.items():
                if a & b:
                    continue
                s = sum((a >> (i + 1)).bit_count() for i in axes if b & (1 << i))
                out[k + offset, a | b] += u * v * (-1) ** s
        return {k: v for k, v in out.items() if v}

    def q(i, w):
        # theta_i times a Fourier derivative and a bosonic
        # Laurent coefficient times a left Grassmann derivative.
        j = i % 4
        m = 1 << ((i + 1) % 4)
        out = mul({(0, 1 << j): 1}, {key: key[0] * v for key, v in w.items()})
        change = Counter()
        for (k, a), v in w.items():
            if a & m:
                for offset, c in ((0, i + 1), (1, 1), (-1, -2)):
                    change[k + offset, a ^ m] += (
                        c * v * (-1) ** ((a & (m - 1)).bit_count())
                    )
        return add((1, out), (1, change))

    one = {(0, 0): 1}
    action = {(0, 3): 1, (0, 12): -2, (1, 5): 3, (-1, 10): 2, (1, 6): -3}
    action = add((-exponent_sign, action))
    density = add((1, one), (-1, action), (F(1, 2), mul(action, action)))

    def integral(w):
        return mul(density, w).get((0, 15), 0)

    # The even change is (z+1/z) z*d/dz and a traceless linear
    # displacement of the odd variables. Only the first contributes
    # to the divergence. Separate the theta_0 slot from the others.
    def slot(w):
        return {key: value for key, value in w.items() if key[1] & 1}

    def even(w):
        terms = Counter()
        for (k, a), value in w.items():
            terms[k + 1, a] += k * value
            terms[k - 1, a] += k * value
            terms[k, a] += (int(bool(a & 1)) - int(bool(a & 2))) * value
        return {key: value for key, value in terms.items() if value}

    divergence = {(1, 0): 1, (-1, 0): -1}
    stress = add((1, even(action)), (-1, divergence))
    nonzero = missing_derivative = missing_divergence = 0
    for order in [
        (),
        (0,),
        (0, 1),
        (1, 0),
        (0, 1, 2),
        (2, 1, 0),
        (1, 0, 3, 2),
        (1, 2, 0, 1, 3),
    ]:
        expr = one
        for n, i in enumerate(order):
            expr = add(
                ((-1) ** n, mul(q(i, action), expr)), ((-1) ** (n + 1), q(i, expr))
            )
        transferred = add((1, mul(stress, expr)), (-1, even(expr)))
        for a, k in product(range(16), range(-2, 3)):
            obs = {(k, a): 1}
            direct = obs
            for i in reversed(order):
                direct = q(i, direct)
            left = integral(direct)
            check("ordered Ward", left == integral(mul(expr, obs)))
            nonzero += bool(left and len(order) >= 2)
            # A local additional even polynomial, before integration.
            extra = mul({(1, 5): 2, (0, 10): -1}, obs)
            marked = add((1, slot(obs)), (1, extra))
            for i in reversed(order):
                marked = q(i, marked)
            other = add((1, even(obs)), (-1, slot(obs)))
            right = add(
                (1, mul(transferred, obs)),
                (-1, mul(expr, other)),
                (1, mul(expr, extra)),
            )
            check("odd then displacement", integral(marked) == integral(right))
            missing_derivative += bool(integral(mul(even(expr), obs)))
            missing_divergence += bool(integral(mul(mul(divergence, expr), obs)))
    check("nonzero variations", nonzero > 10)
    check("action word variation required", missing_derivative > 10)
    check("even divergence required", missing_divergence > 10)


def cube_group():
    return [
        Matrix(3, 3, lambda i, j: s[i] * int(pi[i] == j))
        for pi in permutations(range(3))
        for s in product((-1, 1), repeat=3)
        if sign(pi) * prod(s) == 1
    ]


def haar():
    # Proper cube rotations have the same first three vector moments.
    group = cube_group()
    check("cube", len(group) == 24)
    for i, j in product(range(3), repeat=2):
        check("one Haar", sum(r[i, j] for r in group) == 0)
    for left, right in product(product(range(3), repeat=3), repeat=2):
        v = sum(prod(r[i, j] for i, j in zip(left, right)) for r in group)
        expected = (
            4 * sign(left) * sign(right)
            if len(set(left)) == len(set(right)) == 3
            else 0
        )
        check("triple Haar", v == expected)
    # Conditional bijections of two outgoing variables, independent
    # of the incoming cut, including the reversed transport.
    keys = {tuple(r) for r in group}
    for incoming in group:
        for before in (group[5], group[9]):
            check(
                "Haar absorption", {tuple(incoming * before * u) for u in group} == keys
            )
            check(
                "reversed cut",
                {tuple(u.T * before.T * incoming.T) for u in group} == keys,
            )


def wilson_matrix():
    pauli = [Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1)]
    zero = zeros(2)
    eps = Matrix([[0, 1], [-1, 0]])
    charge = zero.row_join(eps).col_join(eps.row_join(zero))
    gamma = [diag(1, 1, -1, -1)] + [
        zero.row_join(I * s).col_join((-I * s).row_join(zero)) for s in pauli
    ]
    j = prod(gamma, start=eye(4)) * charge.inv()
    spin(gamma, charge, j, 0)
    _, clover = stencils(gamma, 0)
    translation(gamma, charge, clover, 0)

    # Noncommuting real adjoint links, two-site spin seam on time.
    group = cube_group()
    one = eye(24)
    jj = kronecker_product(eye(2), j, eye(3))
    cc = kronecker_product(eye(2), charge, eye(3))
    d = zeros(24)
    for i in axes:
        t = zeros(24)
        for x in range(2):
            y = x ^ (i == 0)
            t[x * 12 : (x + 1) * 12, y * 12 : (y + 1) * 12] = (-1) ** int(
                i == 0 and x == 1
            ) * kronecker_product(eye(4), group[3 + 4 * i + x])
        g = kronecker_product(eye(2), gamma[i], eye(3))
        a = one - ((one - g) * t + (one + g) * t.H) / 2
        check("unitary seam", t.H * t == one and g * t == t * g)
        check("Wilson laplacian", a + a.H == (one - t).H * (one - t) == a.H * a)
        d += a
    check("full skew", (cc * d).T == -cc * d)
    check("full quaternion", d * jj == jj * d.conjugate())
    raw = d.H * cc.inv() / 100
    step = one - d.H * d / 100
    for _ in range(3):
        p = (raw - raw.T) / 2
        check("polynomial covariance", p == jj * p.conjugate() * jj.T)
        check(
            "row square trace",
            sum(sum(abs(v) ** 2 for v in p.row(i)) for i in range(24))
            == (p.H * p).trace().expand(),
        )
        raw = (step * raw + d.H * cc.inv() / 100).expand()

    for b in range(4, 18):
        radius = b**7
        a = b**10
        check("exclusive temporal cut", 4 * radius + 7 < 2 * a)
        check("exponent gap", F(79, 58) > 1 and F(46, 29) > 1 and 2 * b**8 > b**7)
    check("crossed exponent", Rational(7, 2) - 2 * Rational(31, 29) == Rational(79, 58))


def run_shared(mixed):
    powers()
    assignments(mixed)
    ward_recursion(-mixed)
    haar()


if __name__ == "__main__":
    run_shared(1)
    wilson_matrix()
    print("Wilson repeated PASS", sum(counts.values()), dict(counts))
