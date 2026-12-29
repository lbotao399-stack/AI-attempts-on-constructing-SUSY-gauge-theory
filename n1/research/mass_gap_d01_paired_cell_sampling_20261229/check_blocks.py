"""Optional numerical diagnostics for the spatial argument. No sampling of the gauge law."""
from collections import Counter
from itertools import combinations
import numpy as np


def check(flag, detail):
    if not flag:
        raise ValueError(detail)


rng = np.random.default_rng(430120)
count = Counter()


def matrix(n, k):
    return rng.normal(size=(n, k)) + 1j*rng.normal(size=(n, k))


def paired(n, k):
    """Quaternion matrix in interlaced complex coordinates."""
    a, b = matrix(n, k), matrix(n, k)
    c = np.empty((2*n, 2*k), dtype=complex)
    c[::2, ::2], c[::2, 1::2] = a, b
    c[1::2, ::2], c[1::2, 1::2] = -b.conj(), a.conj()
    return c


def unit(a):
    return np.linalg.qr(a, mode="reduced")[0]


def top(a, r):
    u, s, _ = np.linalg.svd(a, full_matrices=False)
    if r < len(s):
        check(s[r-1]-s[r] > 1e-11, "near tie at a spectral cut")
    return u[:, :r] @ u[:, :r].conj().T


def op(a):
    return np.linalg.svd(a, compute_uv=False)[0]


def rank(a):
    return int((np.linalg.svd(a, compute_uv=False) > 1e-9).sum())


# Each compression has a different range. Test the entire product
# in application order, then deliberately reverse it.
for depth in (2, 3, 4, 5):
    n = 10*depth
    for _ in range(12):
        # The map is a restriction of an isometry. Add a distinct
        # complement outside the ball to keep the diagnostic cuts simple.
        a = unit(paired(n//2, 2*depth+1))*np.repeat(np.linspace(0.91, 0.2, 2*depth+1), 2)
        projections = []
        loss = 0
        for j in range(1, depth+1):
            z = 10*j
            p = np.eye(n, dtype=complex)
            p[:z, :z] = top(a[:z], 2*(2*j-1))
            projections.append(p)
            loss += op(a - p @ a)
        good, bad = a, a
        for p in reversed(projections):
            good = p @ good
        for p in projections:
            bad = p @ bad
        check(op(a-good) <= loss+1e-9, "telescoping")
        for j in range(1, depth+1):
            cap = 2*(2*j-1)
            check(rank(good[:10*j]) <= cap, "nested rank")
            count["bad_order"] += int(rank(bad[:10*j]) > cap)
            count["prefixes"] += 1
check(count["bad_order"] > 30, "weak reversal control")

# Pluecker coordinates of a normalized alternating tensor.
# Leading and secondary restrictions live in the same cells.
for cells in range(2, 7):
    for degree in range(2, min(2*cells, 4)+1):
        delta = 1/(64*degree**2)
        eta = np.sqrt(delta * 0.85)
        select = np.asarray(list(combinations(range(4*cells), degree)))
        allowed = np.ones(len(select), dtype=bool)
        for i in range(degree):
            for j in range(degree):
                if i != j:
                    allowed &= ((select[:, i]//4 != select[:, j]//4) |
                                (select[:, i] % 4 < 2))
        for _ in range(5):
            v = np.vstack((np.sqrt(1-eta*eta)*np.eye(2*cells),
                           eta*unit(paired(cells, cells))))
            frame = []
            for c in range(cells):
                local = v[[2*c, 2*c+1, 2*(cells+c), 2*(cells+c)+1]]
                u, sigma, _ = np.linalg.svd(local, full_matrices=True)
                check(sigma[2]**2 <= delta, "second eigenvalue")
                frame.append(u.conj().T @ local)
            w = np.vstack(frame) @ unit(matrix(2*cells, degree))
            squares = np.abs(np.linalg.det(w[select]))**2
            check(abs(squares.sum() - 1) < 1e-10, "Cauchy-Binet")
            check(squares[~allowed].sum() <= degree*(degree-1)*delta+1e-10,
                  "ordered loss")
            count["minor_rows"] += len(select)
            count["tensor"] += 1

# Test the conjugate column convention, a common trim and a trim
# varying with each matching box. Compute the actual escape constants.
def null(a):
    _, s, v = np.linalg.svd(a, full_matrices=True)
    return v.conj().T[:, int((s > 1e-10).sum()):]


def kyfan(a, r):
    return np.linalg.norm(np.linalg.svd(a, compute_uv=False)[:r])


for trial in range(9):
    boxes, size = 8, 24
    n, target, broad = boxes*size, 26, 36
    left, right = unit(paired(n//2, broad//2)), unit(paired(n//2, broad//2))
    values = np.repeat(np.linspace(1.5, 0.5, broad//2), 2)
    values[target:] /= 50
    z0 = (left*values) @ right.T
    high = 1e-5*unit(paired(n//2, n//2))
    mixed = z0 + high
    active = np.arange(n) >= 9
    common = [0, 1]
    kernel = unit(matrix(n, 2))
    old = unit(matrix(n, 3))
    ub, labels, nu = [], [], 1.0
    for c in range(boxes):
        indices = np.arange(c*size+5, (c+1)*size-5)
        indices = indices[active[indices]]
        # Use the conjugate input space W=conj(U).
        rectangular = np.eye(n, dtype=complex)[:, indices]
        own = [2+2*c, 3+2*c]
        barred = common+own
        trim = np.vstack((kernel.T, old.conj().T @ mixed.T,
                          right[:, barred].conj().T @ z0.T))
        w = rectangular @ null(trim @ rectangular)
        check(w.shape[1] >= 1 and np.linalg.norm(trim @ w) < 1e-9, "trim")
        ub.append(w)
        labels.extend([c]*w.shape[1])
        free = active & (np.arange(n)//size != c)
        space = np.delete(right, barred, axis=1)
        nu = min(nu, np.linalg.svd(space[free], compute_uv=False)[-1])
    w = np.hstack(ub)
    nu = min(nu, np.linalg.svd(np.delete(right, common, axis=1)[active],
                                compute_uv=False)[-1])
    b = (z0.T @ w)[active]
    j = (high.T @ w)[active]
    near = (np.arange(n)[active, None]//size == np.asarray(labels)[None, :])
    trace = np.linalg.norm(w.conj().T @ left[:, :target].conj())**2
    k = kyfan(b, target)
    check(trace >= target/64 and nu > 0.10, "nonvacuous")
    check(k >= nu*min(values[:target])*np.sqrt(trace)-1e-8, "common trim")
    check(kyfan(near*b, target) <= np.sqrt(1-nu*nu)*k+1e-8, "pinching")
    check(op(near*j) <= 1.00001e-5, "high cost")
    far = np.linalg.norm((~near)*(b+j))
    check(far >= (1-np.sqrt(1-nu*nu))*k - 2e-5*np.sqrt(target)-1e-8,
          "separated extension")
    count["trims"] += boxes
# Independent exterior lower bounds do not give a lower bound on sums.
x, y = np.array([1., 1.]), np.array([1., -1.])
check(min(abs(x[1]), abs(y[1])) == 1 and (x+y)[1] == 0, "common control")
print("PASS " + " ".join(f"{k}={v}" for k, v in sorted(count.items())))
