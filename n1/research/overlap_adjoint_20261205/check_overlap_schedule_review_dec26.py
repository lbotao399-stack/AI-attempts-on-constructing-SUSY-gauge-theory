"""Finite checks for overlap_schedule_review_claude_dec26.md.

Run: python3 -I -B -W error check_overlap_schedule_review_dec26.py

The programs are independent of the checkers of the reviewed packages. They test identities, signs and dimensions of
the reviewed notes on small lattices and in small algebras. They do not test an estimate or a limit.
"""
from itertools import combinations, permutations, product
from math import comb

import numpy as np

COUNT = 0


def check(ok, text):
    global COUNT
    COUNT += 1
    if not ok:
        raise SystemExit("FAILED: " + text)


SIGMA = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
O2, I2 = np.zeros((2, 2)), np.eye(2)
CHIR = np.diag([1, 1, -1, -1]).astype(complex)
SPIN_J = np.array([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]], complex)
CHARGE = np.linalg.inv(SPIN_J) @ CHIR
GAMMA = [np.block([[O2, -1j * s], [1j * s, O2]]) for s in SIGMA] + [np.block([[O2, I2], [I2, O2]]).astype(complex)]


def pfaffian(a):
    """Pfaffian by elimination. A zero pivot row gives zero, so singular matrices are allowed."""
    a, n, out = np.array(a, complex), len(a), 1.0
    if n % 2:
        return 0.0
    for k in range(0, n - 1, 2):
        p = k + 1 + int(np.argmax(abs(a[k, k + 1:])))
        if abs(a[k, p]) < 1e-14:
            return 0.0
        if p != k + 1:
            a[[k + 1, p]] = a[[p, k + 1]]
            a[:, [k + 1, p]] = a[:, [p, k + 1]]
            out = -out
        out *= a[k, k + 1]
        if k + 2 < n:
            t = a[k, k + 2:] / a[k, k + 1]
            a[k + 2:, k + 2:] -= np.outer(t, a[k + 1, k + 2:]) - np.outer(a[k + 1, k + 2:], t)
    return out


def adjoint_link(rng, size):
    a = rng.normal(size=3) * size
    m = np.array([[0, a[2], -a[1]], [-a[2], 0, a[0]], [a[1], -a[0], 0]])
    w, v = np.linalg.eigh(1j * m)
    return ((v * np.exp(-1j * w)) @ v.conj().T).real


class Overlap:
    """The half overlap matrix D with the Wilson kernel at mass one on a small torus."""

    def __init__(self, sides, bc, links=None):
        self.sites = list(product(*[range(n) for n in sides]))
        self.index = {x: i for i, x in enumerate(self.sites)}
        color = 3 if links else 1
        size, one = 4 * color, np.eye(color)
        dim = len(self.sites) * size
        wilson = 3 * np.eye(dim, dtype=complex)
        for x in self.sites:
            i = self.index[x] * size
            for m in range(4):
                y, sign = list(x), 1
                y[m] += 1
                if y[m] == sides[m]:
                    y[m], sign = 0, bc[m]
                j, u = self.index[tuple(y)] * size, links[x, m] if links else one
                wilson[i:i + size, j:j + size] -= 0.5 * sign * np.kron(np.eye(4) - GAMMA[m], u)
                wilson[j:j + size, i:i + size] -= 0.5 * sign * np.kron(np.eye(4) + GAMMA[m], u.T)
        count = len(self.sites)
        g5 = np.kron(np.eye(count), np.kron(CHIR, one))
        self.w, v = np.linalg.eigh(g5 @ wilson)
        self.d = 0.5 * (np.eye(dim) + g5 @ (v * np.sign(self.w)) @ v.conj().T)
        self.c = np.kron(np.eye(count), np.kron(CHARGE, one))
        self.pair = -np.linalg.inv(self.c @ self.d)
        self.dim, self.size, self.color = dim, size, color

    def mirror(self, sides, mu):
        """Reflection in the link planes at -1/2 (the seam) and at (n - 1)/2, with the spin matrix C gamma_mu."""
        perm = np.zeros((len(self.sites),) * 2)
        for x in self.sites:
            perm[self.index[x], self.index[x[:mu] + (sides[mu] - 1 - x[mu],) + x[mu + 1:]]] = 1
        return np.kron(perm, np.kron(CHARGE @ GAMMA[mu], np.eye(self.color)))


# ------------------------------ 1. Grid halves: reflection of the literal overlap
def check_reflection():
    for g in GAMMA:
        s = CHARGE @ g
        check(np.allclose(s.T, s) and np.allclose(s.conj() @ s, np.eye(4)), "the reflection matrix is an involution")
    rng, sides, bc = np.random.default_rng(3), (2, 2, 2, 4), (-1,) * 4
    links = {(x, m): adjoint_link(rng, 0.35) for x in product(*[range(n) for n in sides]) for m in range(4)}
    here = Overlap(sides, bc, links)
    for mu in range(4):
        def theta(x):
            return x[:mu] + (sides[mu] - 1 - x[mu],) + x[mu + 1:]
        turned = {}
        for x in here.sites:
            for m in range(4):
                y = x[:mu] + ((x[mu] + 1) % sides[mu],) + x[mu + 1:]
                turned[x, m] = links[theta(x), m] if m != mu else links[theta(y), m].T
        there, s = Overlap(sides, bc, turned), here.mirror(sides, mu)
        check(abs(there.d.conj() @ s - s @ here.d).max() < 1e-12, "reflection of the overlap matrix")
        ci = np.linalg.inv(here.c)

        def mean(rows, op):
            """Ordinary rows (0), equation rows with their own square subtracted (1), rows with common noise (2)."""
            m = np.zeros((len(rows),) * 2, complex)
            for i, j in combinations(range(len(rows)), 2):
                (f, a), (h, b) = rows[i], rows[j]
                x = (f @ op.d if a == 1 else f) @ op.pair @ (h @ op.d if b == 1 else h)
                if a == b == 1:
                    x -= f @ op.d @ op.pair @ op.d.T @ h
                if a == b == 2:
                    x += 0.37 * f @ ci @ h
                m[i, j], m[j, i] = x, -x
            return pfaffian(m)
        for kinds in ((0, 0), (0, 1), (2, 2), (0, 1, 2, 2), (1, 0, 1, 2), (2, 1, 0, 0)):
            rows = [(rng.normal(size=here.dim) + 1j * rng.normal(size=here.dim), a) for a in kinds]
            left = mean([(s @ f.conj(), a) for f, a in rows][::-1], here)
            right = np.conj(mean(rows, there))
            check(abs(left - right) < 1e-11 * (1 + abs(right)) and abs(right) > 1e-6, "adjoint of a word")


# ------------------------------ 2. positivity of odd and even words, and the exit sign
def check_positivity():
    rng = np.random.default_rng(5)

    def lowest(sides, mu, bc):
        op = Overlap(sides, bc)
        s, half = op.mirror(sides, mu), [i for i in range(op.dim) if op.sites[i // 4][mu] >= sides[mu] // 2]

        def row():
            r = np.zeros(op.dim, complex)
            r[half] = rng.normal(size=len(half)) + 1j * rng.normal(size=len(half))
            return 3 * r / np.linalg.norm(r)
        out = []
        for degrees in ((1, 1, 1, 3, 3, 3), (0, 2, 2, 2, 4)):
            words = [[row() for _ in range(k)] for k in degrees]
            m = np.zeros((len(words),) * 2, complex)
            for i, a in enumerate(words):
                for j, b in enumerate(words):
                    rows = [s @ f.conj() for f in a][::-1] + b
                    m[i, j] = pfaffian([[f @ op.pair @ h for h in rows] for f in rows]) if rows else 1
            check(abs(m - m.conj().T).max() < 1e-11, "the reflected form is Hermitian")
            out.append(np.linalg.eigvalsh((m + m.conj().T) / 2)[0])
        return out
    for sides, mu in (((2, 2, 2, 8), 3), ((2, 8, 2, 2), 1)):
        check(min(lowest(sides, mu, (-1,) * 4)) > 1e-3, "positive for spin antiperiodic on the axis")
    check(max(lowest((2, 2, 2, 8), 3, (-1, -1, -1, 1))) < -1e-3, "control: indefinite for periodic spin on the axis")


# ------------------------------ 3. Contacts (1) and Local (7), also at zero vacuum Pfaffian
LINES = 2                                     # real color and site lines for each spin slot
SLOTS = 4 * LINES
SPIN2 = np.array([[0, 1], [-1, 0.0]])


def sign(a, b):
    n, a = 0, a >> 1
    while a:
        n, a = n + bin(a & b).count("1"), a >> 1
    return -1 if n & 1 else 1


def wedge(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            if x and not a & b:
                out[a | b] = out.get(a | b, 0) + sign(a, b) * x * y
    return out


def exponential(form):
    n, out = len(form), {}
    for s in range(1 << n):
        idx = [i for i in range(n) if s >> i & 1]
        if len(idx) % 2 == 0:
            out[s] = pfaffian(form[np.ix_(idx, idx)]) if idx else 1.0
    return out


def check_contacts():
    rng = np.random.default_rng(5)

    def noise(*shape):
        return rng.normal(size=shape) + 1j * rng.normal(size=shape)
    spin = np.kron(np.eye(2), np.kron(SPIN2, np.eye(LINES)))
    gamma = np.kron(np.diag([1, -1.0]), np.eye(2 * LINES))
    charge = -spin @ gamma
    inverse, plus = np.linalg.inv(charge), (np.eye(SLOTS) + gamma) / 2
    minus, dim = np.eye(SLOTS) - plus, 1 << SLOTS
    lower = []
    for i in range(SLOTS):
        m = np.zeros((dim, dim))
        for s in range(dim):
            if s >> i & 1:
                m[s ^ 1 << i, s] = (-1) ** bin(s & (1 << i) - 1).count("1")
        lower.append(m)
    raise_ = [m.T for m in lower]
    letters = [sum((plus @ spin)[i, k] * raise_[k] + minus[i, k] * lower[k] for k in range(SLOTS))
               for i in range(SLOTS)]

    def ket(pairs):
        v = np.zeros(dim, complex)
        v[0] = 1
        for u in reversed([c for p in pairs for c in p]):
            v = sum(u[i] * raise_[i] for i in range(SLOTS)) @ v
        return v

    def lines(projection, number):
        """Pairs (u, -J conj u) in the range of the projection, and the matrix of all columns."""
        out, q = [], np.zeros((SLOTS, 0), complex)
        for _ in range(number):
            u = projection @ noise(SLOTS)
            for _ in range(2):
                u = u - q @ (q.conj().T @ u)
            u = u / np.linalg.norm(u)
            out.append((u, -spin @ u.conj()))
            q = np.column_stack([q, *out[-1]])
        return out, q
    vacuum = ket([(np.eye(SLOTS)[k].astype(complex), -spin @ np.eye(SLOTS)[k]) for k in range(LINES)])
    unit = pfaffian(charge)
    a, first = lines(plus, LINES - 1)
    b, second = lines(minus, 1)
    whole = np.eye(SLOTS)
    cases = {"generic": lines(whole, LINES), "two lines missing": lines(whole, 0),
             "two lines more": lines(whole, 2 * LINES), "one line missing": lines(whole, LINES - 1),
             "kernels of both chiralities": (a + b, np.column_stack([first, second]))}
    for name, (pairs, q) in cases.items():
        full = q @ q.conj().T if q.shape[1] else np.zeros((SLOTS, SLOTS))
        d = plus @ full + minus @ (np.eye(SLOTS) - full)
        action, state = charge @ d, ket(pairs)
        check(np.allclose(action, -action.T), "the action is skew")
        # the coefficients <vacuum, X_i ... X_k state>
        coefficient = {}
        for s in range(1 << SLOTS):
            v = vacuum.conj()
            for i in range(SLOTS):
                if s >> i & 1:
                    v = v @ letters[i]
            coefficient[s] = v @ state

        def substitute(columns):
            forms = [{1 << j: columns[i, j] for j in range(columns.shape[1])} for i in range(SLOTS)]
            cache, out = {0: {0: 1.0}}, {}
            for s in range(1, 1 << SLOTS):
                top = s.bit_length() - 1
                cache[s] = wedge(cache[s ^ 1 << top], forms[top])
            for s, c in coefficient.items():
                if abs(c) > 1e-15:
                    for t, x in cache[s].items():
                        out[t] = out.get(t, 0) + c * x
            return out
        # two equation rows F, two ordinary rows V with common births, and one retained row with all four spins
        root, n_out = np.sqrt(0.37), 1
        f, v, keep = noise(2, SLOTS), noise(2, SLOTS), np.kron(np.eye(4), rng.normal(size=(n_out, LINES)))
        births = noise(2, 2)
        births = births - births.T
        total = 4 + 4 * n_out
        corner = np.zeros((total, total), complex)
        corner[:2, :2], corner[2:4, 2:4] = -f @ d @ inverse @ f.T, births
        rows = np.vstack([f @ d, root * v, keep])
        big = np.block([[corner, rows], [-rows.T, action]])
        direct = {}
        for s in range(1 << total):
            idx = [i for i in range(total) if s >> i & 1] + list(range(total, total + SLOTS))
            direct[s] = pfaffian(big[np.ix_(idx, idx)]) / unit
        inner, outer = np.zeros((total, total), complex), np.zeros((total, total), complex)
        inner[:2, 2:4] = root * f @ inverse @ v.T
        inner[2:4, 2:4] = (births + 0.37 * v @ inverse @ v.T) / 2
        outer[:2, 4:], outer[2:4, 4:] = f @ inverse @ keep.T, root * v @ inverse @ keep.T
        outer[4:, 4:] = keep @ inverse @ keep.T / 2
        columns = np.hstack([np.zeros((SLOTS, 2)), root * v.T, keep.T])
        formula = wedge(exponential(outer - outer.T), wedge(exponential(inner - inner.T), substitute(columns)))
        worst = max(abs(direct[s] - formula.get(s, 0)) for s in direct)
        check(worst < 1e-12 * max(abs(x) for x in direct.values()), "Contacts (1): " + name)
        check(name == "generic" or abs(direct[0]) < 1e-12, "zero vacuum Pfaffian: " + name)
        # Local (7): || (e zeta) T ||^2 = || T || <xi, sigma (e zeta)(e' zeta) T> on two output lines
        n_out = 2
        ket_out = substitute(np.kron(np.eye(4), rng.normal(size=(n_out, LINES))).T.astype(complex))

        def slot(c, s, k):
            return (2 * c + s) * n_out + k
        pairs_out = [(c, k) for c in (0, 1) for k in range(n_out)]
        full_lines = []
        for r in range(len(pairs_out) + 1):
            for sub in combinations(pairs_out, r):
                m, sg = {0: 1.0}, 1
                for c, k in sub:
                    m = wedge(m, wedge({1 << slot(c, 0, k): 1.0}, {1 << slot(c, 1, k): 1.0}))
                    sg = sg if c == 0 else -sg
                full_lines += [(s, sg * x) for s, x in m.items()]

        def norm(p):
            return np.sqrt(sum(abs(x) ** 2 for x in p.values()))

        def reading(p):
            return sum(x * p.get(s, 0) for s, x in full_lines)
        check(abs(norm(ket_out) - reading(ket_out)) < 1e-10 * norm(ket_out), "norm of the ket: " + name)
        turn = np.kron(np.eye(2), np.kron(SPIN2, np.eye(n_out)))
        for c in (0, 1):
            e = np.zeros(4 * n_out, complex)
            e[2 * c * n_out:2 * (c + 1) * n_out] = noise(2 * n_out)
            one, two = ({1 << i: x for i, x in enumerate(row)} for row in (e, e.conj() @ turn))
            left = norm(wedge(one, ket_out)) ** 2
            right = norm(ket_out) * (1 if c == 0 else -1) * reading(wedge(one, wedge(two, ket_out)))
            check(abs(left - right) < 1e-10 * norm(ket_out) ** 2, "Local (7): " + name)


# ------------------------------ 4. Columns and Derivatives: the spaces of local fields
PRIME = 2**31 - 1


def dimensions(top):
    """dim V_w from the characters of SU(2), with weights in half units up to 2 w = top."""
    curvature = [6 * comb(r + 3, 3) - 4 * comb(r + 2, 3) + comb(r + 1, 3) for r in range(top)]
    series = {(0, 0): 1}
    for unit, number, fermion in ([(4 + 2 * r, curvature[r], False) for r in range(top // 2)]
                                  + [(3 + 2 * r, 4 * comb(r + 3, 3), True) for r in range(top // 2)]):
        for m in (-1, 0, 1):
            new = {}
            for (w, z), c in series.items():
                for j in range((top - w) // unit + 1):
                    a = comb(number, j) if fermion else comb(number + j - 1, j)
                    if a:
                        new[w + j * unit, z + j * m] = new.get((w + j * unit, z + j * m), 0) + c * a
            series = new
    return [series.get((w, 0), 0) - series.get((w, 1), 0) if w else 0 for w in range(top + 1)]


def jets(degree):
    """Polynomials in four variables through a degree, with coefficients modulo PRIME."""
    monomials = [m for m in product(range(degree + 1), repeat=4) if sum(m) <= degree]
    index = {m: i for i, m in enumerate(monomials)}
    table = [(i, j, index[tuple(map(sum, zip(a, b)))]) for i, a in enumerate(monomials) for j, b in enumerate(monomials)
             if sum(a) + sum(b) <= degree]

    def times(a, b):
        out = np.zeros(np.broadcast_shapes(a.shape, b.shape), np.int64)
        for i, j, k in table:
            out[..., k] = (out[..., k] + a[..., i] * b[..., j] % PRIME) % PRIME
        return out

    def slope(a, mu):
        out = np.zeros_like(a)
        for m, i in index.items():
            if m[mu]:
                out[..., index[m[:mu] + (m[mu] - 1,) + m[mu + 1:]]] = a[..., i] * m[mu] % PRIME
        return out

    def bracket(a, b):
        turn = ((1, 2), (2, 0), (0, 1))
        out = [(times(a[..., x, :], b[..., y, :]) - times(a[..., y, :], b[..., x, :])) % PRIME for x, y in turn]
        return np.stack(out, -2)

    def covariant(pot, field):
        out = np.stack([(slope(field, mu) + bracket(pot[:, mu][:, None], field)) % PRIME for mu in range(4)], 1)
        return out.reshape(len(out), -1, 3, len(monomials))
    return len(monomials), slope, bracket, covariant


def rank(m):
    m, r = m.copy() % PRIME, 0
    for c in range(m.shape[1]):
        found = np.nonzero(m[r:, c])[0]
        if len(found) == 0:
            continue
        k = r + int(found[0])
        if k != r:
            m[[r, k]] = m[[k, r]]
        m[r] = m[r] * pow(int(m[r, c]), PRIME - 2, PRIME) % PRIME
        rows = np.nonzero(m[r + 1:, c])[0] + r + 1
        m[rows] = (m[rows] - m[rows, c][:, None] * m[r][None] % PRIME) % PRIME
        r += 1
        if r == len(m):
            break
    return r


def check_fields():
    dims = dimensions(24)
    check([dims[w] for w in (6, 7, 8, 9, 10, 11, 12)] == [6, 24, 85, 196, 460, 960, 2065], "dim V_w for w = 3 ... 6")
    free = [sum(c * dims[w - 2 * i] for i, c in enumerate((1, -4, 6, -4, 1)) if w >= 2 * i) for w in range(25)]
    check(min(free) >= 0 and free[6:11] == [6, 24, 61, 100, 156], "complements of the total derivatives, w <= 12")
    size, slope, bracket, covariant = jets(2)
    rng = np.random.default_rng(5)

    def dot(a, b):
        out = 0
        for c in range(3):
            out = (out + a[:, :, None, c] * b[:, None, :, c] % PRIME) % PRIME
        return out.reshape(len(out), -1)

    def cross(a, b):
        out = [(a[:, :, None, x] * b[:, None, :, y] % PRIME - a[:, :, None, y] * b[:, None, :, x] % PRIME) % PRIME
               for x, y in ((1, 2), (2, 0), (0, 1))]
        return np.stack(out, -1).reshape(len(a), -1, 3)

    def words(points, spinors, build):
        """Rank of ordered covariant words on random jets in a general gauge, antisymmetrized in the spinors."""
        pot = rng.integers(0, PRIME, (points, 4, 3, size))
        curv = [np.stack([(slope(pot[:, n], m) - slope(pot[:, m], n) + bracket(pot[:, m], pot[:, n])) % PRIME
                          for m, n in combinations(range(4), 2)], 1)]
        curv.append(covariant(pot, curv[0]))
        slots = []
        for _ in range(spinors):
            jet = [rng.integers(0, PRIME, (points, 4, 3, size))]
            for _ in range(2):
                jet.append(covariant(pot, jet[-1]))
            slots.append([x[..., 0] for x in jet])
        curv, out = [x[..., 0] for x in curv], 0
        for p in permutations(range(spinors)):
            parity = sum(p[i] > p[j] for i, j in combinations(range(spinors), 2))
            out = (out + (-1) ** parity * build(curv, [slots[i] for i in p])) % PRIME
        return rank(out)
    cat = np.concatenate
    check(words(20, 2, lambda f, x: dot(x[0][0], x[1][0])) == 6, "pairs")
    check(words(40, 1, lambda f, x: dot(f[0], x[0][0])) == 24, "currents")
    found = words(40, 0, lambda f, x: dot(f[0], f[0])) + words(90, 2, lambda f, x: dot(x[0][0], x[1][1]))
    check(found == dims[8], "weight 4")
    found = (words(220, 1, lambda f, x: cat([dot(f[0], x[0][1]), dot(f[1], x[0][0])], 1))
             + words(40, 3, lambda f, x: dot(cross(x[0][0], x[1][0]), x[2][0])))
    check(found == dims[9], "weight 9/2")
    found = (words(150, 0, lambda f, x: dot(f[0], f[1]))
             + words(400, 2, lambda f, x: cat([dot(x[0][0], x[1][2]), dot(x[0][1], x[1][1])], 1)))
    check(found == dims[10], "weight 5")


# ------------------------------ 5. Bands: products of boxes with varying orders
def box(m, q):
    return np.sin(m * q / 2) / (m * np.sin(q / 2))


def symbol(p, ratios, orders):
    """The accumulated structure function v of Bands for a list of steps, coarsest first."""
    width = int(np.prod(ratios)) if ratios else 1
    shifts = np.array(list(product(range(-(width // 2), width // 2 + 1), repeat=4)), float)
    q = (p + 2 * np.pi * shifts) / width
    wave = np.ones(len(q))
    for t, (el, order) in enumerate(zip(ratios, orders)):
        wave = wave * np.prod(box(el, int(np.prod(ratios[t + 1:])) * q), -1) ** order
    k, s = np.sum(1 - np.cos(q), -1) - 1, np.sin(q)
    return ((wave**2 / (np.sqrt(k * k + np.sum(s * s, -1)) + k))[:, None] * s).sum(0) / width


def check_bands():
    rng = np.random.default_rng(1)
    q = rng.uniform(-0.05, 0.05, (5, 4))
    steps = np.prod(box(3, 27 * q), -1) ** 5 * np.prod(box(9, 3 * q), -1) ** 6 * np.prod(box(3, q), -1) ** 7
    whole = np.prod(box(81, q), -1) ** 5 * np.prod(box(27, q), -1) * np.prod(box(3, q), -1)
    check(abs(steps / whole - 1).max() < 1e-13, "Bands (3) for the orders 5, 6, 7 and the ratios 3, 9, 3")
    for rest, orders in (([3], [6]), ([], []), ([3], [5])):
        p, out = rng.uniform(-np.pi, np.pi, 4), 0
        for shift in product((-1, 0, 1), repeat=4):
            fine = (p + 2 * np.pi * np.array(shift)) / 3
            out = out + np.prod(box(3, fine)) ** 10 / 3 * symbol(fine, rest, orders)
        check(abs(symbol(p, [3] + rest, [5] + orders) - out).max() < 1e-13, "Bands (2) at a change of order")


def main():
    with np.errstate(all="ignore"):                       # some BLAS libraries give false warnings in matrix products
        check_reflection()
        check_positivity()
        check_contacts()
        check_fields()
        check_bands()
    print("PASS", COUNT, "comparisons; estimates and limits are not tested")


if __name__ == "__main__":
    main()
