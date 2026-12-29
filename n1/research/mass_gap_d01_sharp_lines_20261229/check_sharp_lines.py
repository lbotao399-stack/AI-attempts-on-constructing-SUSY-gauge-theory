"""Independent finite checks for sharp_lines.md. Run with python3 -I -B -W error."""
from itertools import combinations, product
from pathlib import Path
import hashlib
import re
import subprocess
import unittest

import numpy as np
from numpy.linalg import norm
from numpy.testing import assert_allclose
import sympy as sp


HERE = Path(__file__).resolve().parent
INPUT = "c9eb248ac7947fc4d526403cf213bfc4d142b7da"
rng = np.random.default_rng(20261229)


def qmatrix(n, m):
    """n by m quaternion matrix in paired complex coordinates."""
    a, b, c, d = rng.normal(size=(4, n, m))
    x, y = a + 1j * b, c + 1j * d
    return np.stack((x, y, -y.conj(), x.conj()), axis=2).reshape(n, m, 2, 2).transpose(
        0, 2, 1, 3
    ).reshape(2 * n, 2 * m)


def partner(x):
    return x.reshape(-1, 2).conj()[:, ::-1].ravel() * np.tile([-1, 1], x.size // 2)


def line(z):
    if not norm(z):
        return np.zeros((len(z), len(z)))
    frame = np.stack((z, partner(z))) / norm(z)
    return frame.conj().T @ frame


def height_masks(values):
    """Group exact ties. Use None for the compulsory kernel."""
    return {v: np.diag(np.repeat([int(x == v) for x in values], 2))
            for v in dict.fromkeys(values)}


def close(a, b):
    assert_allclose(a, b, atol=2e-9, rtol=2e-9)


def le(a, b):
    if not np.isfinite([a, b]).all() or a > b + 2e-8 * max(1, b):
        raise AssertionError((a, b))


def metrics(a):
    p, s, rh = np.linalg.svd(a, full_matrices=True)
    dp = np.ones(p.shape[0])
    dm = np.ones(rh.shape[1])
    dp[:len(s)] = dm[:len(s)] = 1 / np.hypot(1, s)
    return (p * dp) @ p.conj().T, (rh.conj().T * dm) @ rh, p, s, rh


def check_line(hp, hm, x, masks, f):
    a = hp @ x @ hm.T
    ap = a.conj().T
    dp, dm, p, s, rh = metrics(a)
    u, v = x @ hm.T @ dm, dp @ hp @ x
    z = f @ u
    q = line(z)
    perp = np.eye(len(z)) - q
    close(q @ q, q)
    close(z @ q, z)
    close(ap @ dp, dm @ ap)
    r = x - u @ ap @ v
    screened = f @ r
    close(f @ x, screened + z @ ap @ dp @ hp @ x)
    # Compute both height expansions separately before summing the norms.
    ys = [z @ ap @ dp @ hp @ e @ u for e in masks]
    for y, e in zip(ys, masks):
        close(f @ e @ u, screened @ e.T @ hm.T @ dm + y)
    rhs = norm(z) * (norm(hm) * norm(v) + 2 * norm(hp) * norm(u @ perp))
    le(sum(map(norm, ys)), rhs)
    le(sum(norm(f @ e @ u) for e in masks), rhs + norm(screened) * norm(hm))

    noncommuting = 0
    for i in range(0, len(s), 2):
        close(s[i], s[i + 1])
        if s[i] < 1e-9:
            continue
        # This random test splits only generic paired singular spaces.
        # The separate rational test uses a higher multiplicity.
        qi = rh[i:i+2].conj().T @ rh[i:i+2]
        pi = p[:, i:i+2] @ p[:, i:i+2].conj().T
        t = norm(z @ qi) / norm(z) if norm(z) else 0
        close(q @ qi @ q, t**2 * q)
        noncommuting += int(norm(q @ qi - qi @ q) > 0.1)
        block = [z @ qi @ ap @ dp @ hp @ e @ u for e in masks]
        for y in block:
            close(t * norm(y @ q), norm(y @ q @ qi))
            le(t * norm(y @ q), norm(y @ qi) + norm(y @ perp @ qi))
        le(sum(norm(y @ qi) for y in block), norm(z) * t * norm(pi @ v) * norm(hm.T @ qi))
        le(sum(norm(y @ perp @ qi) for y in block),
           norm(z) * t * norm(pi @ hp) * norm(u @ perp @ qi))
    return noncommuting


def pf(a):
    """Ordered Pfaffian recurrence, including odd size and empty complementary word."""
    if len(a) % 2:
        return 0j
    if len(a) == 0:
        return 1
    total = 0j
    for j in range(1, len(a)):
        if a[0, j]:
            keep = [k for k in range(1, len(a)) if k != j]
            total += (-1)**(j + 1) * a[0, j] * pf(a[np.ix_(keep, keep)])
    return total


def exterior_ket(b, k, holes, *marks):
    """Read the full unscreened array. No division by a vacuum coefficient."""
    rows = np.vstack((*marks, b))
    pairs = rows @ k @ rows.T
    cols = rows[:, holes]
    border = np.block([[pairs, cols], [-cols.T, np.zeros((len(holes), len(holes)))]])
    result = []
    for count in range(len(b) + 1):
        for subset in combinations(range(len(b)), count):
            idx = [*range(len(marks)), *(s + len(marks) for s in subset),
                   *range(len(rows), len(border))]
            result.append(pf(border[np.ix_(idx, idx)]))
    return np.asarray(result)


def exterior_trial(mode):
    # One positive line of each sign in the output, plus compulsory slots.
    # Positive singular values include a tie. Native mixed inverse magnitudes
    # are specified directly in this algebra check.
    values = [2, 2, 0.5]
    if mode != "regular":
        values.insert(0, None)
    masks = height_masks(values)
    x = np.diag(np.repeat([v or 0 for v in values], 2))
    n = len(x)
    k = np.block([[0*x, x], [-x.T, 0*x]])
    holes = [] if mode == "regular" else [0, 1, n, n+1]
    hp, hm = qmatrix(1, len(values)), qmatrix(1, len(values))
    if holes:
        hp[:, :2] = hm[:, :2] = 0
    lead = np.empty((0, 2*n))
    if holes:
        lead = np.eye(2*n)[holes].astype(complex)
        lead[:2, 2:n] = qmatrix(1, len(values)-1)
        lead[2:, n+2:] = qmatrix(1, len(values)-1)
        if mode == "deficient":
            lead = lead[2:]
    b = np.vstack([lead, np.hstack([hp, 0*hp]), np.hstack([0*hm, hm])])
    f = qmatrix(1, len(values))[0]
    w = partner(f)
    t = qmatrix(1, len(values))[0]
    def plus(row):
        return np.r_[row, 0*row]
    def minus(row):
        return np.r_[0*row, row]
    def ket(*marks):
        return exterior_ket(b, k, holes, *marks)
    base = ket()
    lam = norm(base)
    a = hp @ x @ hm.T
    dp, dm, *_ = metrics(a)
    u, v = x @ hm.T @ dm, dp @ hp @ x
    r = x - u @ a.conj().T @ v
    terms = {}
    for c, d in product(masks, repeat=2):
        l, m = f @ masks[c], w @ masks[d]
        z = ket(plus(l), plus(m))
        terms[c, d] = z
        if c is None or d is None:
            continue
        # Same chirality, including repeated quaternion line.
        vecs = np.stack((l @ u, m @ u))
        area = abs(np.linalg.det(vecs))
        close(norm(z), lam * area)
        # Opposite chirality has an extra scalar, including off the diagonal.
        other = t @ masks[d]
        mixed = ket(plus(l), minus(other))
        scalar = l @ r @ other.T
        close(np.vdot(base, mixed), lam**2 * scalar)
        close(norm(mixed)**2, lam**2 * (norm(l @ u)**2 * norm(v @ other.T)**2
                                        + abs(scalar)**2))
    for d in masks:
        close(sum(terms[c, d] for c in masks), ket(plus(f), plus(w @ masks[d])))
    for c in masks:
        close(sum(terms[c, d] for d in masks), ket(plus(f @ masks[c]), plus(w)))
    close(sum(terms.values()), ket(plus(f), plus(w)))
    if mode == "deficient":
        close(lam, 0)
        if norm(terms[None, None]) < 1e-8:
            raise AssertionError("the missing pair must be supplied by the zero atom")
    elif not any(norm(z) > 1e-8 for (c, d), z in terms.items() if c == d and c is not None):
        raise AssertionError("the same-line wedge must be exercised")


def model_pfs(s, singular):
    """Both examples in mixed_rows §5, computed with rational ordered minors."""
    from fractions import Fraction
    from functools import lru_cache

    delta = Fraction(1, s)
    one = Fraction(1)
    rows = [[one if (i // 2 == j // 4 and i % 2 == j % 2) else 0
             for j in range(8)] for i in range(4)]
    x = [0, s] if singular else [s, Fraction(s, 2)]
    holes = [0, 1, 4, 5] if singular else []
    def minor(vectors):
        size = len(vectors)
        a = [[sum(x[j//2]*(v[j]*w[4+j]-v[4+j]*w[j]) for j in range(4))
              for w in vectors] + [v[j] for j in holes] for v in vectors]
        a.extend([[-v[j] for v in vectors]+[0]*len(holes) for j in holes])

        @lru_cache(None)
        def at(t):
            if not t:
                return one
            return sum((-1)**(j+1)*a[t[0]][t[j]]*at(t[1:j]+t[j+1:])
                       for j in range(1, len(t)) if a[t[0]][t[j]])
        return at(tuple(range(size+len(holes))))

    def array(*marks):
        return [minor([*marks, *r]) for k in range(5) for r in combinations(rows, k)]

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    vacuum = array()
    lam = one if singular else one + (3*Fraction(s, 2))**2
    if dot(vacuum, vacuum) != lam**2:
        raise AssertionError("complete output norm")
    prob = one if singular else Fraction(1, s**2)
    # Check all one-coordinate insertions, including the compulsory lines.
    probes = [array([int(i == j) for i in range(8)]) for j in range(8)]
    mass = prob*sum(dot(a, a) for a in probes)/lam
    if mass > 12 or prob*lam > 4:
        raise AssertionError("uniform one-probe budget")

    def component(row, c):
        return [t if (j//2) % 2 == c else 0 for j, t in enumerate(row)]

    u = [delta*r for r in rows[0]]
    v = rows[2]
    parts = {(c, d): array(component(u, c), component(v, d))
             for c, d in product(range(2), repeat=2)}
    for j in range(2):
        if [x+y for x, y in zip(parts[j, 0], parts[j, 1])] != array(component(u, j), v):
            raise AssertionError("first star")
        if [x+y for x, y in zip(parts[0, j], parts[1, j])] != array(u, component(v, j)):
            raise AssertionError("second star")
    selected = parts[1, 1] if singular else parts[0, 1]
    return prob*abs(dot(vacuum, selected))/lam


def slot_operator(dimension, row, array, create):
    """Exterior insertion or bilinear contraction, using the ordered output basis."""
    subsets = [s for j in range(dimension + 1) for s in combinations(range(dimension), j)]
    index = {s: i for i, s in enumerate(subsets)}
    out = np.zeros_like(array)
    for i, s in enumerate(subsets):
        for n, j in enumerate(s):
            k = index[s[:n] + s[n+1:]]
            dst, src = (i, k) if create else (k, i)
            out[dst] += (-1)**n * row[j] * array[src]
    return out


def interpolation_trial(mode):
    """Independent bordered Pfaffian and matching calculations, q = 1."""
    # Use two equal positive heights and recover a different height on
    # the two signs. On the compulsory stratum recover both zero slots.
    values = [None if mode != "regular" else 3, 8, 2, 2]
    sel = height_masks(values)
    x = np.diag(np.repeat([v or 0 for v in values], 2))
    n = len(x)
    k = np.block([[0*x, x], [-x.T, 0*x]])
    masks = {v: np.kron(np.eye(2), h) for v, h in sel.items()}
    masks.setdefault(None, np.zeros_like(k))
    holes = [0, 1, n, n+1] if mode != "regular" else []
    hp, hm = qmatrix(1, len(values)), qmatrix(1, len(values))
    if mode == "deficient":
        hp[:, :2] = 0
    b = np.block([[hp, 0*hp], [0*hm, hm]])
    base = exterior_ket(b, k, holes)
    lam = norm(base)
    if (mode == "deficient") != (lam < 1e-10):
        raise AssertionError("unexpected compulsory rank")
    f = np.r_[qmatrix(1, len(values))[0], np.zeros(n)]
    signs = (1, 0, 1, 0)
    rows, lifts, residuals = [], [], []
    for i, sign in enumerate(signs):
        row = np.zeros(2*n, dtype=complex)
        row[sign*n:(sign+1)*n] = qmatrix(1, len(values))[0]
        recover = [None]
        if mode == "regular":
            recover += [8 if sign else 3]
        if mode == "deficient" and sign == 0:
            row[:2] = 0
        low = sum(masks[d] for d in recover)
        inverse = np.linalg.pinv(b @ low)
        lift = {d: row @ masks[d] @ inverse for d in recover}
        for d, coeff in lift.items():
            close(coeff @ b @ low, row @ masks[d])
        rows.append(row)
        lifts.append(lift)
        residuals.append([(row, None)] + [(-z @ b, d) for d, z in lift.items()])

    def ket(*args):
        return exterior_ket(b, k, holes, *args)

    def exterior(c, v):
        return slot_operator(len(b), c, v, True)

    fwords = {c: ket(f @ p) for c, p in masks.items()}
    yf = sum(map(norm, fwords.values()))
    ef = sum(norm(ket(f, e))**2 for e in np.eye(len(k)))**0.5
    close(sum(fwords.values()), ket(f))
    # Independently remove every positive column at a mixed pair.
    w = rows[0]
    matrix = {(c, d): ket(f @ pc, w @ pd)
              for c, pc in masks.items() for d, pd in masks.items()}
    total = sum(map(norm, matrix.values()))
    off = 0
    for d, pd in masks.items():
        if d is None:
            continue
        coeff = w @ pd @ k @ b.T
        for c in masks:
            # Swapping w to the front cancels the sign of passing f.
            z = exterior(coeff, fwords[c])
            if c == d:
                z += (f @ k @ pd.T @ w.T)*base
            else:
                off += norm(z)
                if norm(coeff):
                    occupied = slot_operator(len(b), coeff.conj()/norm(coeff),
                                             fwords[c], False)
                    close(norm(z)**2, norm(coeff)**2 *
                          (norm(fwords[c])**2 - norm(occupied)**2))
            close(z, matrix[c, d])
    le(off, total)
    le(total, sum(norm(ket(f @ p, w)) for p in masks.values()) +
       2*sum(norm(ket(f, w @ p)) for d, p in masks.items() if d is not None) + 4*off)

    alpha, cost, cap, pair = [], [], [], {}
    for i, group in enumerate(residuals):
        high = [p for d, p in masks.items() if d not in lifts[i]]
        alpha.append(sum(map(norm, lifts[i].values())))
        cap.append(sum(norm(r) for r, _ in group))
        cost.append(sum(norm(r @ p @ k @ b.T) for r, _ in group for p in high))
        for r, _ in group:
            le(lam * sum(abs(f @ k @ p.T @ r.T) for p in high),
               norm(r)*ef + norm(ket(f))*sum(norm(r @ p @ k @ b.T) for p in high))
        for j in range(i):
            common = [p for d, p in masks.items() if d not in lifts[i] and d not in lifts[j]]
            pair[j, i] = sum(abs(r @ p @ k @ t.T) for r, _ in group
                             for t, _ in residuals[j] for p in common)

    def majorant(indices):
        if not indices:
            return 1
        i, *others = indices
        out = (alpha[i] + cost[i])*majorant(others)
        for j in others:
            out += pair[i, j]*majorant([n for n in others if n != j])
        return out

    # Expand an independent interpolated recursion, keeping f as the final
    # external mark. Compare every ordered coefficient, not just the norm.
    def derived(jobs, last):
        if not jobs:
            return ket(*last)
        i, d = jobs[0]
        tail = jobs[1:]
        sign = (-1)**(len(tail) + len(last))
        rest = derived(tail, last)
        if d in lifts[i]:
            out = sign * slot_operator(len(b), lifts[i][d], rest, False)
            part = [-lifts[i][d] @ b @ p for e, p in masks.items() if e not in lifts[i]]
        else:
            out = np.zeros_like(rest)
            part = [rows[i] @ masks[d]]
        for r in part:
            out += sign * exterior(r @ k @ b.T, rest)
            for t, (j, e) in enumerate(tail):
                h = r @ k @ masks[e].T @ rows[j].T
                out += (-1)**t * h * derived(tail[:t] + tail[t+1:], last)
            if last:
                out += (-1)**len(tail) * (r @ k @ last[0].T) * derived(tail, [])
        return out

    for size in range(len(rows)+1):
        indices = list(range(size))
        v, vf = 0., 0.
        active = [d for d in masks if norm(masks[d])]
        for heights in product(active, repeat=size):
            direct = [rows[i] @ masks[d] for i, d in enumerate(heights)]
            unmarked = ket(*direct)
            v += norm(unmarked)
            if len(set(heights)) <= 1 or heights == tuple(active[i % len(active)] for i in indices):
                close(unmarked, derived(list(enumerate(heights)), []))
            for c in active:
                last = [f @ masks[c]]
                marked = ket(*direct, *last)
                vf += norm(marked)
                if len(set(heights)) <= 1 or heights == tuple(active[i % len(active)] for i in indices):
                    close(marked, derived(list(enumerate(heights)), last))
        h = majorant(indices)
        le(v, lam * h)
        le(vf, yf*h + sum((ef*cap[i]+norm(ket(f))*cost[i]) *
                           majorant([j for j in indices if j != i]) for i in indices))
        if mode != "deficient" and min(vf, v) == 0:
            raise AssertionError("nontrivial comparison required")



class SharpLines(unittest.TestCase):
    def test_scalar_obstructions(self):
        from fractions import Fraction
        for s in [2, 37, 10**20, 10**80]:
            self.assertEqual(model_pfs(s, False), Fraction(3, 4))
            self.assertEqual(model_pfs(s, True), 1)

    def test_input_sources(self):
        root = HERE.parents[2]
        refs = {ref for doc in ("sharp_lines.md", "mixed_rows.md", "interpolation.md")
                for ref in re.findall(r"\]\((\.\.[^)]+\.md)\)", (HERE/doc).read_text())}
        self.assertGreaterEqual(len(refs), 10)
        for name in sorted(refs):
            path = (HERE/name).resolve()
            data = subprocess.check_output(["git", "show", f"{INPUT}:{path.relative_to(root)}"],
                                           cwd=HERE)
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(),
                             hashlib.sha256(data).hexdigest(), name)

    def test_paired_blocks(self):
        noncommuting = 0
        for k in range(64):
            values = [0, 2, 2, 0.5, 3, 1/8]
            masks = list(height_masks(values).values())[1:]
            x = np.diag(np.repeat(values, 2))
            hp = qmatrix(k % 3 + 1, len(values))
            hm = qmatrix((k // 3) % 3 + 1, len(values))
            f = qmatrix(1, len(values))[0]
            noncommuting += check_line(hp, hm, x, masks, f)
            if k % 8 == 0:
                check_line(hp, hm, x, masks, 0*f)
                check_line(0*hp, hm, x, masks, f)
        self.assertGreater(noncommuting, 15)

    def test_singular_separation(self):
        # Quaternion scalar entries tensor I_2. In that subalgebra HS norms
        # below are reduced real Frobenius norms, giving a stricter inequality.
        # The off-diagonal contribution of the first two heights cancels
        # only in A, so bounding it after the sum would miss the example.
        rat, diag, mat = sp.Rational, sp.diag, sp.Matrix
        for m in [2, 10**10, 10**60]:
            large = (m - rat(1, m))/2
            small = rat(3, 4)
            d = diag(2/(m+rat(1, m)), rat(4,5))
            hp, ht = mat([[1,1,0], [0,0,1]]), mat([[1,1],[0,-2],[0,1]])
            x = diag(large, large/2, small)
            a = hp*x*ht
            self.assertEqual(a, diag(large, small))
            self.assertEqual((sp.eye(2)+a.T*a)*d*d, sp.eye(2))
            u, v = x*ht*d, d*hp*x
            e = [diag(1,0,0), diag(0,1,0), diag(0,0,1)]
            if m == 2:
                e = [e[0] + e[2], e[1]]  # exact tied height and repeated singular block
            for z in [mat([[1,0]]), mat([[0,1]]), mat([[1,1]]), mat([[rat(1,10**60), 1]])]:
                q = z.T*z / z.norm()**2
                perp = sp.eye(2)-q
                blocks = [sp.eye(2)] if m == 2 else [diag(1,0), diag(0,1)]
                for qi in blocks:
                    t = (z*qi).norm()/z.norm()
                    self.assertEqual(q*qi*q, t**2*q)
                    ys = [z*qi*a.T*d*hp*p*u for p in e]
                    for y in ys:
                        self.assertEqual((y*q*qi).norm()**2, t**2*(y*q).norm()**2)
                    # Exact Cauchy on squared lengths in each height.
                    for y, p in zip(ys, e):
                        self.assertLessEqual((y*qi).norm()**2,
                            (z*qi).norm()**2 * (qi*v*p).norm()**2 * (p*ht*qi).norm()**2)
                        self.assertLessEqual((y*perp*qi).norm()**2,
                            (z*qi).norm()**2 * (qi*hp*p).norm()**2 * (p*u*perp*qi).norm()**2)

    def test_interpolation(self):
        for mode in ("regular", "full", "deficient"):
            with self.subTest(mode=mode):
                interpolation_trial(mode)

    def test_exterior_word(self):
        for mode in ("regular", "full", "deficient"):
            with self.subTest(mode=mode):
                exterior_trial(mode)


if __name__ == "__main__":
    unittest.main(verbosity=2)
