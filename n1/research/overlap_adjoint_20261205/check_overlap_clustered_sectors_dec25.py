"""Finite checks for overlap_clustered_sectors_dec25.md.

Spin matrices, transfer matrices with two ground states and one classical process. No bound of the packets,
no limit and no interacting overlap integral is tested.
"""
import itertools
import math

import numpy as np

SIGMA = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
ZERO, ONE = np.zeros((2, 2)), np.eye(2)
GAMMA = [np.block([[ZERO, 1j * s], [-1j * s, ZERO]]) for s in SIGMA]
GAMMA.append(np.block([[ZERO, ONE], [ONE, ZERO]]).astype(complex))
CHIR = np.diag([1.0, 1, -1, -1]).astype(complex)
EPS = np.array([[0.0, 1], [-1, 0]])
CHARGE = -np.block([[EPS, ZERO], [ZERO, EPS]]).astype(complex) @ CHIR
PAIRS = list(itertools.combinations(range(4), 2))


def fail_unless(ok, *what):
    if not ok:
        raise AssertionError(*what)


def wedge(m):
    """The action on ordered pairs of letters."""
    return np.array([[m[a, c] * m[b, d] - m[a, d] * m[b, c] for c, d in PAIRS] for a, b in PAIRS])


def check_reflections(rng):
    """Theta reverses the order. It acts on one letter by S and on two by -S^S, both with conjugation."""
    spin = [CHARGE @ g for g in GAMMA]
    pair = [-wedge(s) for s in spin]
    for s, p in zip(spin, pair):                              # the reversed product of two reflected letters
        for i, (a, b) in enumerate(PAIRS):
            product = np.outer(s[b], s[a])
            fail_unless(np.allclose(p[i], [product[c, d] - product[d, c] for c, d in PAIRS]), "pairs reverse the order")
    for a, b in itertools.product(range(4), repeat=2):
        square = spin[a].conj() @ spin[b]
        fail_unless(np.allclose(square, np.eye(4)) if a == b else np.allclose(square, -spin[b].conj() @ spin[a]),
                    "reflections of one letter")
        fail_unless(np.allclose(pair[a] @ pair[b].conj(), pair[b] @ pair[a].conj()), "reflections commute on pairs")
    plus, minus = PAIRS.index((0, 1)), PAIRS.index((2, 3))
    vector = [k for k in range(6) if k not in (plus, minus)]
    fixed = np.eye(6)
    for a, b in itertools.combinations(range(4), 2):
        turn = pair[a] @ pair[b].conj()
        fail_unless(np.allclose(turn[:, plus], np.eye(6)[plus]) and np.allclose(turn[:, minus], np.eye(6)[minus]),
                    "scalars are fixed")
        values = np.sort(np.linalg.eigvals(turn[np.ix_(vector, vector)]).real)
        fail_unless(np.allclose(values, [-1, -1, 1, 1]), "two components change sign")
        fixed = fixed @ (np.eye(6) + turn) / 2
    fail_unless(np.linalg.matrix_rank(fixed) == 2, "only the scalars are invariant")
    for p in pair:
        fail_unless(np.allclose(np.abs(p[:, plus]), np.eye(6)[minus]) and np.allclose(p @ p.conj(), np.eye(6)),
                    "the scalars are exchanged")
    # A constant odd mode has an antisymmetric two-point matrix.
    for s in spin:
        k = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        k = k - k.T
        k = k + (s @ k.T @ s.T).conj()                        # the value of the reflected word is the conjugate
        form = s @ k
        fail_unless(np.allclose(form, form.conj().T) and abs(np.trace(form)) < 1e-12, "odd constant mode")
        low, high = np.linalg.eigvalsh(form)[[0, -1]]
        fail_unless(low < -1e-3 and high > 1e-3, "odd constant mode is not positive")


class Mixture:
    """A sum of transfer matrix models, each with one ground state of eigenvalue one."""

    def __init__(self, rng, weights, size=5):
        self.weights, self.blocks = np.array(weights), []
        for _ in weights:
            q = np.linalg.qr(rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size)))[0]
            energy = np.concatenate([[0], np.sort(rng.uniform(0.4, 2, size - 1))])
            self.blocks.append((q, energy))
        self.size = size

    def step(self, i, t):
        q, e = self.blocks[i]
        return (q * np.exp(-t * e)) @ q.conj().T

    def local(self, rng):
        return [rng.normal(size=(self.size,) * 2) + 1j * rng.normal(size=(self.size,) * 2) for _ in self.weights]

    def vacuum(self, i):
        return self.blocks[i][0][:, 0]

    def value(self, word, weights=None):
        """word = [(time, matrices)] in increasing time."""
        total = 0
        for i, w in enumerate(self.weights if weights is None else weights):
            psi, last = self.vacuum(i), None
            for time, a in reversed(word):
                psi = a[i] @ (psi if last is None else self.step(i, last - time) @ psi)
                last = time
            total += w * np.vdot(self.vacuum(i), psi)
        return total


def star(a):
    return [m.conj().T for m in a]


def check_stacks(model, a, g, base, kappa, gap=2.0, side=300.0, count=600):
    """Proof of Lemma 4 with averages over long time windows: the Schwarz step, the moves and the limit in n."""
    times = (np.arange(count) + 0.5) * side / count

    def window(i, m):
        """The mean of exp(-t H) m exp(-(side - t) H) over the window."""
        q, energy = model.blocks[i]
        weight = np.exp(-np.outer(times, energy))
        inner = (weight[:, :, None] * weight[::-1][:, None, :]).mean(axis=0)
        return q @ (inner * (q.conj().T @ m @ q)) @ q.conj().T

    def value(below, above):
        """Lists of windows, from bottom to top, on the two sides of the reflected pair of g."""
        total = 0
        for i, w in enumerate(model.weights):
            step, psi = model.step(i, gap), model.vacuum(i)
            for m in reversed(above):
                psi = step @ window(i, m[i]) @ psi
            psi = g[i].conj().T @ model.step(i, 2.0) @ g[i] @ psi
            for m in reversed(below):
                psi = window(i, m[i]) @ step @ psi
            total += w * np.vdot(model.vacuum(i), psi)
        return total

    stack, values = [a], []
    for n in range(8):
        now = value([], stack)
        doubled = value([star(m) for m in reversed(stack)], stack)
        moved = value([], stack + [star(m) for m in reversed(stack)])
        fail_unless(abs(now)**2 <= base * doubled.real * (1 + 1e-9), "Schwarz inequality for stacks")
        if n < 3:
            fail_unless(abs(moved - doubled) < 0.01 * abs(doubled), "moving the lower windows")
        values.append(abs(now) * base ** (2**n - 1))
        fail_unless(values[0] <= (values[n] * 1.1 ** (2**n - 1)) ** (2.0**-n) * (1 + 1e-9), "iterated inequality")
        fail_unless(abs(now) <= base * kappa ** (2**n), "bound of a stack")
        stack = stack + [star(m) for m in reversed(stack)]


def check_extreme_points(rng):
    model = Mixture(rng, [0.3, 0.7])
    a, g = model.local(rng), model.local(rng)
    reflected = [(-1.0, star(g)), (1.0, g)]
    base = model.value(reflected).real
    means = [np.vdot(model.vacuum(i), a[i] @ model.vacuum(i)) for i in range(2)]
    parts = [model.value(reflected, w) for w in ([1, 0], [0, 1])]
    limit = sum(w * p * m for w, p, m in zip(model.weights, parts, means))

    def average(side, start, below):
        points = np.arange(start, start + side, 0.5)
        if below:
            return np.mean([model.value([(-t, a)] + reflected) for t in points])
        return np.mean([model.value(reflected + [(t, a)]) for t in points])

    errors = [max(abs(average(side, 2.0, below) - limit) for below in (False, True)) for side in (50, 400)]
    fail_unless(errors[1] < 0.2 * errors[0] and errors[1] < 0.05 * base, "the same limit on both sides", errors)
    kappa = max(np.linalg.norm(m, 2) for m in a)
    fail_unless(abs(limit) <= kappa * base, "domination")
    # Stacks of 2^n averages of A or its reflection: Schwarz (7) and the limit in n.
    check_stacks(model, a, g, base, kappa)
    # Long averages of the shifts tend to the projection to the vacuum of each part.
    for i in range(2):
        mean = np.mean([model.step(i, t) for t in np.arange(0, 2000, 0.5)], axis=0)
        fail_unless(np.linalg.norm(mean - np.outer(model.vacuum(i), model.vacuum(i).conj()), 2) < 5e-3, "projection")
    real = [(m + m.conj().T) / 2 for m in a]
    mean = [np.vdot(model.vacuum(i), real[i] @ model.vacuum(i)).real for i in range(2)]
    centre = float(np.dot(model.weights, mean))
    eps = 1 / (2 * max(np.linalg.norm(m, 2) for m in real))
    for sign in (1, -1):
        moved = [w * (1 + sign * eps * (m - centre)) for w, m in zip(model.weights, mean)]
        fail_unless(min(moved) >= 0 and abs(sum(moved) - 1) < 1e-12 and abs(moved[0] - model.weights[0]) > 1e-4,
                    "a mixture is not extreme")
    pure = Mixture(rng, [1.0])
    b = pure.local(rng)
    left, right = pure.value([(0, b)]), pure.value([(0, b), (60.0, b)])
    fail_unless(abs(right - left**2) < 1e-9 * (1 + abs(left)**2), "a part clusters")


def check_constant(rng, side=1.0, power=9):
    """Lemma 5: a bound with a constant for all lengths gives the bound without it."""
    model = Mixture(rng, [0.4, 0.6], size=4)
    words = [model.local(rng) for _ in range(3)]

    def norm(a):
        """The growth rate of (a* a)^(2^n), which is all that the assumption controls."""
        best = 0
        for i in range(2):
            half = model.step(i, side / 2)
            m = half @ a[i].conj().T @ model.step(i, side) @ a[i] @ half
            scale = np.linalg.norm(m)
            m = m / scale
            log = math.log(scale)
            for _ in range(power):
                m = m @ m
                size = np.linalg.norm(m)
                m, log = m / size, 2 * log + math.log(size)
            best = max(best, math.exp(log / 2 ** (power + 1)))
        return best

    rates = [norm(a) for a in words]
    weights = [0.9, 0.1]                                      # another functional, at most 9/4 times the first
    worst = 0
    for count in (1, 2, 5, 9):
        for _ in range(20):
            pick = rng.integers(0, 3, size=count)
            value = model.value([(side * k, words[j]) for k, j in enumerate(pick)], weights)
            worst = max(worst, abs(value) / math.prod(rates[j] for j in pick))
    fail_unless(worst <= 1 + 1e-2, "the constant improves", worst)
    # The rates are attained by long alternating products, so they cannot be replaced by smaller ones.
    for a, rate in zip(words, rates):
        ratio = [abs(model.value([(side * k, a if k % 2 else star(a)) for k in range(n)])) for n in (40, 80)]
        fail_unless(abs((ratio[1] / ratio[0]) ** (1 / 40) / rate - 1) < 0.05, "the rate is attained")
    return worst


def check_constant_in_space(mass=0.35):
    """sigma(t) = +-1, constant in space. It is positive on both axes, clusters in the mean, keeps space averages."""
    def corr(times):
        times = sorted(times)
        return 0.0 if len(times) % 2 else math.exp(-2 * mass * sum(times[1::2]) + 2 * mass * sum(times[::2]))

    times = [0.5, 1.0, 2.0, 3.5]
    words = [w for n in range(4) for w in itertools.combinations(times, n)]
    gram = np.array([[corr([-t for t in u] + list(v)) for v in words] for u in words])
    fail_unless(np.linalg.eigvalsh(gram)[0] > -1e-12, "positive in time")
    signed = [w for n in range(4) for w in itertools.combinations([-1.5, -0.5, 0.5, 2.0], n)]
    gram = np.array([[corr(list(set(u) ^ set(v))) for v in signed] for u in signed])
    fail_unless(np.linalg.eigvalsh(gram)[0] > -1e-12, "positive in space")
    grid = lambda side: np.arange(0, side, 0.25)
    box = [np.mean([corr([0.0, 5.0 + t]) for t in grid(side)]) for side in (20, 2000)]
    pair = [np.mean([[math.exp(-2 * mass * abs(s - t)) for s in grid(side)] for t in grid(side)]) for side in (20, 200)]
    fail_unless(box[1] < 1e-2 * box[0] * 2 and pair[1] < 0.2 * pair[0], "averages over boxes vanish")
    fail_unless(all(abs(corr([t + 1.7 for t in w]) - corr(w)) < 1e-12 for w in words), "translation invariance")
    fail_unless(corr([0.0, 1.0]) > 0.4, "the correlation at two fixed times does not depend on the distance in space")


def check_faces(rng):
    """The choice of an offset for a grid, on one axis."""
    for _ in range(300):
        count, width = int(rng.integers(1, 5)), float(rng.uniform(0.2, 3))
        side = 2 * count * (width + 2) * 1.01
        starts = rng.uniform(-50, 50, size=count)
        starts = np.concatenate([starts, 7.0 - starts - width])    # the words and their images at a plane
        ends = np.sort(np.concatenate([(starts - 1) % side, (starts + width + 1) % side]))
        tries = [(x + y) / 2 for x, y in zip(ends, np.append(ends[1:], ends[0] + side))]
        distance = lambda face: min(min(abs((face - s + side / 2) % side - side / 2),
                                        abs((face - s - width + side / 2) % side - side / 2))
                                    if (face - s) % side > width else 0 for s in starts)
        fail_unless(max(distance(f) for f in tries) >= 1 - 1e-9, "faces that avoid all supports")


def main():
    rng = np.random.default_rng(20261225)
    check_reflections(rng)
    print("reflections: two invariant scalars, no odd constant mode")
    for _ in range(5):
        check_extreme_points(rng)
    print("extreme points: domination and clustering")
    print(f"improved constant: worst ratio {max(check_constant(rng) for _ in range(5)):.3f}")
    check_constant_in_space()
    print("a mode constant in space is not excluded")
    check_faces(rng)
    print("PASS")


if __name__ == "__main__":
    main()
