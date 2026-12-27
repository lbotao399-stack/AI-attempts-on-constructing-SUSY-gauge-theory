"""Finite checks for overlap_schedule_breaking_dec26.md.

Run: python3 -I -B -W error check_overlap_schedule_breaking_dec26.py

Exponents and the selection rule are exact. The recursions are tested in models with random matrices of the sizes
that the note states. No estimate of an array, no limit and no property of the lattice measure is tested.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

import numpy as np

COUNT = 0


def check(ok, text):
    global COUNT
    COUNT += 1
    if not ok:
        raise SystemExit("FAILED: " + text)


def mm(a, b):
    """Matrix product. einsum avoids false floating point warnings of some BLAS libraries."""
    return np.einsum("ij,j...->i...", a, b)


# ---------------------------------------------------------------- 1. exponents
def check_exponents():
    """The exponents of A = M_{0,s} and B = M_{s,N}, so M_{0,N} = A B, at eps = 1/200 and eps_1 = 1/100."""
    e, e1, half = Q(1, 200), Q(1, 100), Q(1, 2)
    both, a, b = (Q(1), Q(1)), (Q(1), Q(0)), (Q(0), Q(1))

    def power(*terms):
        return tuple(sum(x[i] * p for x, p in terms) for i in (0, 1))
    # (16): the inverse normalization (12) times (10)
    minus = power((both, half + e), (b, -Q(3, 2) + e))
    check(minus == (half + e, -1 + 2 * e) and minus[1] <= -Q(1, 20), "(16)")
    # y: the row G' beside the reflected raw current, over the lower bound of the raw current
    y = power((both, -Q(3, 2) + e), (both, half + e), (both, -1 + 2 * e1))
    check(y == (-2 + 2 * e1 + 2 * e,) * 2, "(16a)")
    plus = power((both, half + e), (b, half + e), (both, y[0]))
    check(plus[0] <= half and plus[1] <= -Q(1, 20), "(16) for the charge +1")
    # terms of one linear step for arrays without readings: constant, linear and other profiles, with L^4 children
    check({4 - Q(11, 2), 4 - 1 - Q(9, 2), 4 - 2 - Q(7, 2)} == {-Q(3, 2)}, "(5)")
    check({4 - Q(9, 2) - 1 + half, 4 - 1 - Q(9, 2) + half, 4 - Q(11, 2) + half} == {Q(-1)}, "(4)")
    check(4 - Q(9, 2) == 4 - 1 - Q(7, 2) == -half, "size of the transport of the channel")
    # one step of Theorem 1: the inverse of the transport times (5)
    check(half - Q(3, 2) == -1 and -1 + Q(1, 1000) < -Q(9, 10), "(11)")
    # Theorem 3: the linear multiplier in units of the target, and the scalars
    for top in (Q(n, 2) for n in range(6, 40)):
        linear = 4 - (top + 1) + (top - 4)
        check(linear == -1 and linear + Q(1, 20) + Q(1, 10) < -Q(4, 5), "multiplier of (17)")


# ---------------------------------------------------------------- 2. the selection rule (15)
def fields(top):
    """Gauge-invariant monomials (n_+, n_-, derivatives, curvatures), and the number."""
    out = [(0, 0, 0, 0, Q(0))]
    for np_, nm, d, f in product(range(6), range(6), range(6), range(5)):
        w = Q(3, 2) * (np_ + nm) + d + 2 * f
        if np_ + nm + f >= 2 and w <= top:
            out.append((np_, nm, d, f, w))
    return out


def check_selection():
    top = Q(13, 2)
    labels = [x for x in fields(6) if x[4]]
    outputs = fields(top + 5)
    # classes: weight, charge modulo four, letters of minus chirality plus derivatives modulo two, letters modulo two
    kinds = sorted({(x[4], (x[0] - x[1]) % 4, (x[1] + x[2]) % 2, (x[0] + x[1]) % 2) for x in labels})
    results = {(y[4], (y[0] - y[1]) % 4, (y[1] + y[2]) % 2, (y[0] + y[1]) % 2) for y in outputs}
    check(len(kinds) == len({(k[0], k[1], k[2]) for k in kinds}), "classes of labels")
    # plus output: the row is odd and has an even number of minus letters plus derivatives
    for charge, shift in ((3, 0), (1, 1)):
        for m in (1, 2):
            for combo in combinations_with_replacement(kinds, m):
                w_j = Q(9, 2) + sum(k[0] - 4 for k in combo)
                q = (charge + sum(k[1] for k in combo)) % 4
                par = sum(k[2] for k in combo) % 2
                odd = (1 + sum(k[3] for k in combo)) % 2
                steps = {w_j - y[0] - n for y in results for n in range(12)
                         if y[1] == q and (y[2] + n) % 2 == par and y[3] == odd and y[0] + n <= w_j}
                check(all(x >= shift and (x - shift) % 2 == 0 for x in steps), "rule (15)")
                # the converse: without the chirality of the letters also odd steps would occur
                loose = {w_j - y[0] - n for y in results for n in range(12) if y[3] == odd and y[0] + n <= w_j}
                check(not loose or w_j < 4 or any((x - shift) % 2 for x in loose), "the rule is not empty")


# ---------------------------------------------------------------- 3. the finest step dominates (Theorem 1)
def schedule(depth, finest):
    """Ratios of the steps 1..depth. They grow by a factor 3 every third step up to the finest one."""
    return [3.0 ** max(3, finest - (depth - s) // 3) for s in range(1, depth + 1)]


def transports(ratios, rng, const):
    out = []
    for el in ratios:
        noise = rng.uniform(-1, 1, (5, 5))
        noise /= np.linalg.norm(noise, 2)
        out.append(el**-0.5 * (rng.uniform(0.5, 2) * np.eye(5) + const / el * noise))
    return out


def deviations(ratios, rng, const):
    ms, size, back, w = transports(ratios, rng, const), 1.0, np.eye(5), {}
    w[1], w[2] = np.array([0, 0, 1.0, 0, 1]), np.array([0, 0, 0, 0, 1.0])
    parts = []
    for s in range(len(ratios) - 1, -1, -1):
        back = mm(ms[s], back)             # M_s ... M_{N-1}
        size *= const * ratios[s] ** -1.5
        worst = 0.0
        for i in (1, 2):
            z = rng.uniform(-1, 1, 5)
            shift = np.linalg.solve(back, z * size / np.linalg.norm(z))
            worst = max(worst, np.linalg.norm(shift))
            w[i] = w[i] + shift
        parts.append(worst)
    q = w[1][4] / w[2][4]
    total = w[1] - q * w[2]
    current = total[2:4] - total[:2]
    return abs(q - 1), np.abs(current - np.array([1, 0])).max(), parts


def check_finest():
    rng = np.random.default_rng(7)
    last = np.inf
    for finest in range(3, 12):
        ratios = schedule(18, finest)
        runs = [deviations(ratios, rng, 2.0) for _ in range(40)]
        worst = max(max(r[0], r[1]) for r in runs)
        check(worst * ratios[-1] < 60, "deviation of order one over the finest ratio")
        check(all(sum(r[2][1:]) < r[2][0] for r in runs), "all other steps together are smaller than the finest one")
        if finest % 4 == 3:
            check(worst < last / 20, "decrease with the finest ratio")
            last = worst


# ---------------------------------------------------------------- 4. products with the breaking (Theorem 3)
class Model:
    """Fields of the weights 3, 7/2, ..., 9 with two components each.

    The linear step has the sizes (2) of Columns: a vector without components below w gives L^{4-w} for all
    components and L^{4-w-1} below w. Weights of both parities are mixed. So a row without components through 9/2 starts
    at the weight 5, and not at 11/2 as in the note. This is harder for the claim. The forcing is a random
    multilinear map of order one in the units of the target.
    """

    def __init__(self, depth, seed):
        self.n, rng = depth, np.random.default_rng(seed)
        self.weights = np.repeat(np.arange(3, 9.01, 0.5), 2)
        dim = len(self.weights)
        self.el = [1.0] + [6.0 + 2.0 * (s // 4) for s in range(1, depth + 1)]     # L_s of the step s -> s - 1
        self.steps, self.pairs = [], []
        for s in range(depth):
            el, w = self.el[s + 1], self.weights
            noise = 0.4 * rng.uniform(-1, 1, (dim, dim))
            size = el ** (4 - w)[None, :] * np.where(w[:, None] > w[None, :], 1.0, 1 / el)
            self.steps.append(np.diag(rng.uniform(0.8, 1.25, dim) * el ** (4 - w)) + size * noise)
            self.pairs.append(0.3 * rng.uniform(-1, 1, (dim, dim, dim)))
        self.dim = dim

    def scale(self, s, w):
        return np.prod([el ** (w - 4) for el in self.el[1:s + 1]])

    def products(self, singles, targets):
        """G_s(I) of Products (4), (5) for all I, in the units M_{0,s}^{w_I - 4}, with r_I = 1."""
        n, out, size = self.n, {}, len(targets)
        for i, column in enumerate(singles):
            out[1 << i] = column
        for mask in sorted(range(1, 1 << size), key=lambda m: bin(m).count("1")):
            if mask in out:
                continue
            top = 4 + sum(targets[i] - 4 for i in range(size) if mask >> i & 1)
            keep = self.weights <= top + 1e-9
            unit = [el ** (top - 4) for el in self.el]
            force = []
            for s in range(n):
                f = np.zeros(self.dim)
                sub = (mask - 1) & mask
                while sub:
                    f += np.einsum("ijk,j,k->i", self.pairs[s], out[sub][s + 1], out[mask ^ sub][s + 1])
                    sub = (sub - 1) & mask
                force.append(f)
            q, z, lift = [None] * (n + 1), [None] * (n + 1), [None] * (n + 1)
            # duals: D_n is the embedding of the kept components, T_s D_{s+1} = D_s M_s
            ident = np.eye(self.dim)[:, keep]
            duals, moves = [None] * n + [ident], [None] * n
            for s in range(n - 1, -1, -1):
                image = mm(self.steps[s], duals[s + 1])
                moves[s] = image[keep] * unit[s + 1]
                duals[s] = np.linalg.solve(image[keep].T, image.T).T
            q[n] = np.zeros(self.dim)
            for s in range(n - 1, 0, -1):
                a = mm(self.steps[s], q[s + 1]) * unit[s + 1] + force[s]
                z[s] = a[keep]
                q[s] = a - mm(duals[s], z[s])
            v = np.zeros(int(keep.sum()))
            g = [None] * (n + 1)
            g[1] = q[1] + mm(duals[1], v)
            for s in range(1, n):
                v = np.linalg.solve(moves[s], v - z[s])
                g[s + 1] = q[s + 1] + mm(duals[s + 1], v)
                again = mm(self.steps[s], g[s + 1]) * unit[s + 1] + force[s]
                check(np.abs(again - g[s]).max() < 1e-8 * (1 + np.abs(g[s]).max()), "(4) gives (5) of Products")
            g[0] = mm(self.steps[0], g[1]) * unit[1] + force[0]
            check(np.abs(g[1][keep]).max(initial=0) < 1e-12, "zero readings at the reference level")
            out[mask] = g
        return out

    def column(self, w):
        """A normalized label of the weight w: one reading at the level 1, with the exact inverse above it."""
        n, keep = self.n, self.weights <= w + 1e-9
        ident = np.eye(self.dim)[:, keep]
        duals, moves = [None] * n + [ident], [None] * n
        for s in range(n - 1, -1, -1):
            image = mm(self.steps[s], duals[s + 1])
            moves[s] = image[keep]
            duals[s] = np.linalg.solve(image[keep].T, image.T).T
        v = (self.weights[keep] == w).astype(float)
        out = [None, mm(duals[1], v)]
        for s in range(1, n):
            v = np.linalg.solve(moves[s] * self.el[s + 1] ** (w - 4), v)
            out.append(mm(duals[s + 1], v))
        out[0] = mm(self.steps[0], out[1]) * self.el[1] ** (w - 4)
        return out

    def breaking(self, rng, change=True):
        """A row without readings through 9/2 at the finest level, and the change of its bare vector that removes the
        sum of all later readings. This is (7), (8), in the units M_{0,s}^{1/2}, with the inverse normalization (12).
        With change=False the bare vector is left as it is."""
        n, keep = self.n, self.weights <= 4.5
        ident = np.eye(self.dim)[:, keep]
        duals, moves = [None] * n + [ident], [None] * n
        for s in range(n - 1, -1, -1):
            image = mm(self.steps[s], duals[s + 1])
            moves[s] = image[keep]
            duals[s] = np.linalg.solve(image[keep].T, image.T).T
        q = [None] * n + [np.where(keep, 0.0, rng.uniform(-1, 1, self.dim))]
        z = [None] * n
        for s in range(n - 1, -1, -1):
            a = mm(self.steps[s], q[s + 1])
            z[s] = a[keep]
            q[s] = a - mm(duals[s], z[s])
        r, out = np.zeros(int(keep.sum())), []
        if not change:
            for s in range(n):                                    # r_0 = -(z_0 + M_0 z_1 + M_0 M_1 z_2 + ...)
                back = z[s]
                for i in range(s - 1, -1, -1):
                    back = mm(moves[i], back)
                r = r - back
        for s in range(n + 1):                                    # r_{s+1} = M_s^{-1}(r_s + z_s)
            out.append((q[s] - mm(duals[s], r)) * self.scale(n, 4.5) / self.scale(s, 4.5))
            if s < n:
                r = np.linalg.solve(moves[s], r + z[s])
        return out


def check_products():
    lists = [(3.0,), (3.5,), (4.0,), (5.0,), (3.0, 3.5), (3.5, 5.0), (4.0, 4.0), (3.0, 3.0, 5.0), (3.5, 3.5, 4.0)]
    # control: without the change of the bare vector the row does not decrease
    size = [np.abs(Model(n, 100).breaking(np.random.default_rng(5), False)[0]).max() for n in (6, 14)]
    check(size[1] > 1e3 * size[0], "control")
    for number, labels in enumerate(lists):
        rows = {}
        for depth in (6, 10, 14):
            model = Model(depth, 100 + number)                    # the coarse steps do not depend on the depth
            rng = np.random.default_rng(5)
            singles = [model.breaking(rng)] + [model.column(w) for w in labels]
            table = model.products(singles, (4.5,) + labels)
            full = (1 << len(singles)) - 1
            rows[depth] = {mask: [np.abs(x).max() for x in table[mask]] for mask in range(1, full + 1)}
            for mask in range(2, full + 1, 2):                    # sets without the breaking
                check(max(rows[depth][mask]) < 1e4, "sets without the breaking are bounded")
        for mask in range(1, full + 1, 2):                        # sets with the breaking, at the fixed levels 0, 1, 2
            for s in range(3):
                size = {n: rows[n][mask][s] for n in rows}
                check(all(size[n] * model.scale(n, 5) ** 0.4 < 5000 * model.scale(s, 5) ** 0.4 for n in rows),
                      "power decrease in the distance to the finest level")
                check(size[14] < size[6] / 100, f"decrease beside {labels} at the level {s}")


def main():
    check_exponents()
    check_selection()
    check_finest()
    check_products()
    print("PASS", COUNT, "comparisons; estimates of arrays and limits are not tested")


if __name__ == "__main__":
    main()
