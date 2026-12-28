"""Finite checks of the moving rows and physical high filter, issue 305.

Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Seeded finite matrices with the chiral circle and quaternionic symmetry.
This does not test the gauge probability, the fit or uniformity of estimates.
"""

from collections import Counter
from math import comb, factorial
import numpy as np

rng = np.random.default_rng(271205)
counts = Counter()
tol = 4e-9


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    counts[label] += 1


def equal(label, x, y):
    check(label, np.allclose(x, y, rtol=tol, atol=tol))


def op(x):
    return np.linalg.norm(x, 2)


def hs(x):
    return np.linalg.norm(x.ravel())


def complex_matrix(m, n):
    return rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n))


def quaternionic_unitary(n):
    # Use a Cayley transform of a paired skew-adjoint matrix.
    a, b = complex_matrix(n, n), complex_matrix(n, n)
    x = np.kron(a, np.diag([1, 0])) + np.kron(a.conj(), np.diag([0, 1]))
    x[0::2, 1::2], x[1::2, 0::2] = b, -b.conj()
    z = (x - x.conj().T) / np.sqrt(n)
    i = np.eye(2*n)
    return np.linalg.solve(i + z, i - z)


def direct_sum(a, b):
    return np.block([[a, np.zeros((a.shape[0], b.shape[1]))],
                     [np.zeros((b.shape[0], a.shape[1])), b]])


def compositions(n):
    if n == 0:
        yield ()
    for k in range(1, n + 1):
        for suffix in compositions(n - k):
            yield (k,) + suffix


def commutators(d, k, height, frame, gap, lam):
    # Compare the ordered chains with a direct diagonal commutator.
    i = np.eye(len(d))
    inverse = np.linalg.inv
    gs = []
    for sign in [-1, 1]:
        r = sign * lam
        t = inverse(r*i + (1-r)*d)
        s = d @ t
        g = (i - d) @ t
        equal("inverse factor", s, inverse(i + r*k))
        equal("shifted inverse", g, k @ s)
        equal("first mark", t @ (gap*d) @ t, -s @ (gap*k) @ s)
        check("operator bounds", max(lam * op(t), op(s), lam * op(g)) <= 1+tol)
        gs.append((s, g))
        for j in range(1, 6):
            acc = np.zeros_like(d)
            for indices in compositions(j):
                term = t
                coef = -factorial(j) * (r-1)**(len(indices)-1)
                for p in indices:
                    term = term @ (gap**p * d) @ t
                    coef /= factorial(p)
                acc += coef * term
            equal("marked chains", acc, gap**j * g)
            # A second calculation from the defining linear equation.
            inhom = -gap**j * d
            for m in range(1, j+1):
                inhom -= comb(j, m) * (1-r) * (gap**m * d) @ (gap**(j-m)*g)
            equal("differentiated equation", t @ inhom, acc)

    s, g = [(x+y)*0.5 for x, y in zip(*gs)]
    equal("symmetric filter", s, inverse(i + lam**2*k.conj().T @ k))
    equal("centered filter", g, k @ s)
    val = height**2/(height**2 + lam**2*(1-height**2))
    equal("physical argument", np.sqrt(val/(1-val+lam**2*val)), height/lam)

    def transition(z):
        y = np.clip(z-1, 0, 1)
        return y**3 * (10-15*y+6*y*y)

    def functional(u):
        return (frame * u) @ frame.conj().T

    target = k @ functional(transition(height/lam))
    # Construct g_lambda(S) with a second spectral calculation.
    ev, basis = np.linalg.eigh(s)
    f = transition(np.sqrt(ev/(1-ev+lam**2*ev))) / ev
    equal("physical high", target, g @ (basis * f) @ basis.conj().T)


def scalar_det(m, n):
    return m[0, 0]*n[1, 1] - m[0, 1]*n[1, 0]


def joint(x, h, original, weights, a, b):
    # Check one ordered pair of output rows at every measured line.
    # x[r] is a two-row matrix before the spin-blind right compression.
    left, right = weights
    mask = left @ right.conj().T
    z = np.array([y @ h.T for y in x])
    v = np.einsum('ij,i,ik->jk', left, a, x[:, 0, :]) @ h.T
    w = np.einsum('ij,i,ik->jk', right.conj(), b, x[:, 1, :]) @ h.T
    actual = (v[:, ::2] * w[:, 1::2] - v[:, 1::2] * w[:, ::2]).sum(axis=0)
    expected = []
    diag_cost = 0.
    for j in range(0, h.shape[0], 2):
        line = z[:, :, j:j+2]
        raw = np.array([[a[k]*b[l]*scalar_det(m, n) for l, n in enumerate(line)]
                        for k, m in enumerate(line)])
        expected.append(np.sum(raw * mask))
        diag_cost += np.sum(np.abs(np.diag(raw)))
        equal("unweighted determinant", np.linalg.det(original[:, j:j+2]),
              sum(scalar_det(m, n) for m in line for n in line))
    equal("joint weights", actual, expected)
    norms = np.array([hs(y)**2 for y in x])
    budget = op(h)**2 * np.sqrt((np.abs(a)**2 @ norms) * (np.abs(b)**2 @ norms))
    check("joint bound", np.sum(abs(actual)) <= budget+tol)
    check("diagonal variation", diag_cost <= budget+tol)
    plain = np.sum(z, axis=0)
    for m in range(0, h.shape[0], 2):
        block = plain[:, m:m+2]
        equal("paired positivity", np.linalg.det(block), hs(block[0])**2)

def kernel_trace(f, h, u, v):
    # The two possible zero-mode tops. u,v are paired frames.
    for same in (False, True):
        vals = []
        for r in (h, np.eye(h.shape[1])):
            total = 0.
            for j in range(0, r.shape[0], 2):
                e = r[j:j+2]
                if same:
                    mat = np.vstack([f, e]) @ u[:, :4]
                else:
                    mat = direct_sum(f @ u[:, :2], e @ v[:, :2])
                val = np.linalg.det(mat)
                check("positive kernel tops", val.real >= -tol and abs(val.imag) <= tol)
                total += val.real
            vals.append(total)
        check("compressed kernel trace", vals[0] <= op(h)**2 * vals[1]+tol)


def model(n, step):
    # Include a repeated positive height and the c=1 sector.
    m = 2*n
    u, v = quaternionic_unitary(n), quaternionic_unitary(n)
    frame = direct_sum(u, v)
    sv = np.geomspace(0.05, 20, n)
    sv[0], sv[1] = 0, sv[2]
    height = np.tile(np.repeat(1/np.sqrt(1+sv**2), 2), 2)
    y = (u * np.repeat(sv, 2)) @ v.conj().T
    z = np.zeros_like(y)
    k = np.block([[z, y], [-y.conj().T, z]])
    i = np.eye(2*m)
    d = np.linalg.inv(i+k)
    j = np.kron(np.eye(n), [[0., 1.], [-1., 0.]])
    c_inv = direct_sum(j, -j)
    equal("skew covariance", (k @ c_inv).T, -k @ c_inv)
    equal("overlap circle", d + d.conj().T, 2*d.conj().T @ d)
    ph = np.tile(np.repeat(rng.random(n), 2), 2)
    gap = ph[:, None] - ph[None, :]
    for lam in (0.0125, 0.09375, 0.25, 0.5, 1.0):
        commutators(d, k, height, frame, gap, lam)

    heights = np.unique(height)
    projections = np.array([(frame * (height == c)) @ frame.conj().T for c in heights])
    pieces = projections @ k
    equal("spectral resolution", pieces.sum(axis=0), k)
    # (cos(log c), sin(log c)) has norm and logarithmic derivative one.
    phase = np.log(heights) + 0.07 * step
    parts = np.einsum('ab,aij->bij', np.column_stack([np.cos(phase), np.sin(phase)]), pieces)
    check("vector commutator", hs(gap*parts) <= 2*hs(gap*k)+tol)

    h = np.kron(rng.normal(size=(n-1, n))/np.sqrt(n), np.eye(2))
    h[2:4] = 0   # Mask a full paired row.
    for sig in (1, -1):
        left, right = (slice(None, m), slice(m, None)) if sig == 1 else (slice(m, None), slice(None, m))
        f = np.kron(rng.normal(size=(1, n))/np.sqrt(n), np.eye(2))
        x = f @ (pieces @ c_inv)[:, left, right]
        equal("row orthogonality", np.einsum('ijk,ljk->il', x, x.conj()),
              np.diag([hs(r)**2 for r in x]))
        orig = f @ (k @ c_inv)[left, right] @ h.T
        r = len(heights)
        a, b = np.exp(1j*rng.normal(size=(2, r)))
        a[heights > 0.6] = 0
        b[heights < 0.1] = 0
        p, q = complex_matrix(r, 3), complex_matrix(r, 3)
        p /= np.linalg.norm(p, axis=1)[:, None]
        q /= np.linalg.norm(q, axis=1)[:, None]
        cells = np.eye(3)[np.arange(r) % 3]
        for weights in [(p, q), (np.eye(r), np.eye(r)), (cells, cells)]:
            joint(x, h, orig, weights, a, b)
        kernel_trace(f, h, u if sig == 1 else v, v if sig == 1 else u)


def relative_product():
    # Noncommuting steps in both changes of basis.
    a = b = relative = np.eye(2)
    for j in range(30):
        unitary = np.linalg.qr(complex_matrix(2, 2))[0]
        step = unitary @ np.diag([1., 1+0.015/(1+j)])
        born = step + (0.75**(29-j)) * complex_matrix(2, 2) * 0.03
        increment = np.linalg.solve(a, np.linalg.solve(step, born) @ a)
        relative = increment @ relative
        check("relative error", op(increment - np.eye(2)) <=
              op(a)*op(np.linalg.inv(a))*op(np.linalg.inv(step))*op(born-step)+tol)
        a, b = step @ a, born @ b
        equal("ordered inverse product", relative, np.linalg.solve(a, b))


if __name__ == "__main__":
    for test in range(12):
        model(5 + test % 4, test)
        relative_product()
    for key, value in sorted(counts.items()):
        print(f"{key}  {value}")
    print(f"Passed {sum(counts.values())} finite checks")
