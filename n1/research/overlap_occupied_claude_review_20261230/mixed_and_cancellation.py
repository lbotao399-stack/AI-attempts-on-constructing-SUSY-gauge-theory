"""Independent finite checks for overlap_occupied_mixed_dec24.md (3)-(5) and
overlap_occupied_cancellation_dec24.md (2)-(4). NumPy only."""
import math
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "4")                        # small matrices: more threads are slower
import numpy as np

rng = np.random.default_rng(1224)
count = 0


def ok(name, cond, info=""):
    global count
    if not cond:
        raise SystemExit(f"FAIL {name}: {info}")
    count += 1


# ---------------------------------------------------------------- mixed
# Two active coordinates a and one external b. S = E_aff + rest; E_aff is an
# affine square with center abar(B) = alin B + nu B^2 + rho B^3.
def quad(n):
    x, w = np.polynomial.hermite_e.hermegauss(n)
    X = np.stack(np.meshgrid(x, x, indexing="ij"), -1).reshape(-1, 2)
    return X, np.outer(w, w).ravel()/(2*np.pi)


X, w = quad(40)


def sym3(T):
    return sum(np.transpose(T, p) for p in
               ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)))/6


for trial in range(40):
    R = rng.normal(size=(2, 2))
    A = R@R.T+np.eye(2)
    C = np.linalg.inv(A)
    root = np.linalg.cholesky(C)
    alin, nu = rng.normal(size=2), rng.normal(size=2)
    b = rng.normal()
    # residual cubic in (a, b): full symmetric tensor on three coordinates
    T = sym3(rng.normal(size=(3, 3, 3)))*0.3
    W1a, W1b = rng.normal(size=2), rng.normal()
    W2 = rng.normal(size=(3, 3))
    W2 = (W2+W2.T)/2

    def cubic(c):
        v = np.concatenate([c, np.full((len(c), 1), b)], 1)
        return np.einsum("ijk,ni,nj,nk->n", T, v, v, v)

    def dcubic(c):
        v = np.append(c, b)
        return 3*np.einsum("ijk,j,k->i", T, v, v)[:2]

    def W2f(c):
        v = np.concatenate([c, np.full((len(c), 1), b)], 1)
        return np.einsum("ij,ni,nj->n", W2, v, v)

    def log_ratio(e):
        c = alin*b+X@root.T                                   # Gaussian about the linear center
        a = c+e*nu*b*b                                        # then shifted by nu_2
        act = -e*cubic(a)
        W = e*(a@W1a+W1b*b)+e*e*W2f(a)
        return math.log(w@np.exp(act+W))-math.log(w@np.exp(act))

    # coefficient extraction by central differences; small e keeps the cubic integrable on the grid
    h = 2e-3
    d1 = (log_ratio(h)-log_ratio(-h))/(2*h)
    d2 = (log_ratio(h)+log_ratio(-h))/(2*h*h)
    c = alin*b+X@root.T
    first = w@(c@W1a+W1b*b)
    ok("(3) first line", abs(d1-first) < 1e-3*(1+abs(first)), (d1, first))
    W1v = c@W1a+W1b*b
    cov = w@(W1v*cubic(c))-(w@W1v)*(w@cubic(c))
    three = w@W2f(c)+W1a@nu*b*b-cov+0.5*(w@W1v**2-(w@W1v)**2)
    ok("(3) second line", abs(d2-three) < 2e-3*(1+abs(three)), (d2, three))
    # (4): with the tadpole that color removes kept explicitly
    lin = alin*b
    tad = 3*np.einsum("ijk,jk->i", T[:2, :2, :2], C)
    ok("(4) with its tadpole", abs(cov-W1a@C@(dcubic(lin)+tad)) < 1e-9*(1+abs(cov)))
    # R_3 = S_3 - (E_aff)_3 and d_a (E_aff)_3 (alin b) = -A nu b^2
    dS3 = dcubic(lin)-A@nu*b*b
    a2 = -C@dS3
    five = (W2f(lin[None])[0]+W1a@a2+np.einsum("ij,ij", W2[:2, :2], C)
            + 0.5*W1a@C@W1a)
    ok("(5) after removing the tadpole", abs(three+W1a@C@tad-five) < 1e-9*(1+abs(five)))
    # affine center alone, or stationary center while keeping the covariance, are both wrong
    ok("controls", abs(W1a@(a2-nu*b*b)) > 1e-9)

# the tadpole vanishes for the invariant cubic of su(2), f_abc on a site triple
eps = np.zeros((3, 3, 3))
for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
    eps[i, j, k], eps[j, i, k] = 1, -1
g = rng.normal(size=(4, 4, 4))
Tc = sym3(np.einsum("xyz,abc->xaybzc", g, eps).reshape(12, 12, 12))
G = rng.normal(size=(4, 4))
Cc = np.kron(G@G.T, np.eye(3))
ok("invariant cubic is non-zero", np.abs(Tc).max() > 1e-3)
ok("no color tadpole", np.abs(np.einsum("ijk,jk->i", Tc, Cc)).max() < 1e-12)

# ---------------------------------------------------------------- cancellation
s0 = np.eye(2, dtype=complex)
sig = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]),
       np.diag([1, -1]).astype(complex)]
Ds = np.array([1j*s0]+sig)


def h1(M, q):
    s = np.sin(q/2)
    z = np.abs(s) < 1e-13
    return np.where(z, 1.0, np.sin(M*q/2)/np.where(z, 1, M*s))


def box(M, q):
    return np.prod(h1(M, q), -1)


def aliases(L):
    r = np.arange(L)-(L-1)//2
    return np.stack(np.meshgrid(r, r, r, r, indexing="ij"), -1).reshape(-1, 4)


def v1(q):
    s = np.sin(q)
    k = -1+np.sum(1-np.cos(q), -1)
    s2 = np.sum(s*s, -1)
    om = np.sqrt(k*k+s2)
    den = np.where(k > 0, om+k, s2/np.where(om-k == 0, 1, om-k))
    return s/den[..., None]


def slash(v):
    return -1j*np.einsum("...m,mba->...ab", v, Ds.conj())


def norm2(n, F):
    """second-moment norm of the inverse transform on an n^4 mesh."""
    G = np.fft.ifftn(F.reshape(n, n, n, n, -1), axes=(0, 1, 2, 3)).reshape(n**4, -1)
    x = np.arange(n)
    x = np.minimum(x, n-x)
    d = np.stack(np.meshgrid(x, x, x, x, indexing="ij"), -1).reshape(-1, 4).sum(1)
    return ((1+d)**2*np.sqrt((np.abs(G)**2).sum(1))).sum()


A0 = rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))
B0 = rng.normal(size=(4, 4, 4))+1j*rng.normal(size=(4, 4, 4))


def inner(q, kind):
    """1: zero of order two in the symbol; 0: only a non-vanishing slope."""
    if kind == 1:
        return np.einsum("...,ab->...ab", np.sum(2-2*np.cos(q), -1), A0)
    return np.einsum("...m,mab->...ab", np.sin(q), B0)


def transferred(L, n, j):
    """Norms for both inputs, (order one, order two)."""
    ax = 2*np.pi*np.arange(n)/n+np.pi/n
    ax = (ax+np.pi) % (2*np.pi)-np.pi
    P = np.stack(np.meshgrid(ax, ax, ax, ax, indexing="ij"), -1).reshape(-1, 4)
    al = aliases(L)
    out = np.zeros((2, len(P), 4, 4), complex)
    ratio = math.sqrt((2/(L+1)) if j == 1 else 1/L)           # theta_L/theta_1
    for i, p in enumerate(P):
        ql = (p+2*np.pi*al)/L
        t = ratio*box(L, ql)**j
        Xl = slash(v1(ql))
        Xc = np.einsum("l,lab->ab", t*t, Xl)
        amp = 1/(1+np.linalg.norm(Xc, 2)**2)
        zp = np.hstack([np.eye(2), Xc.conj().T])*amp
        zm = np.hstack([-Xc, np.eye(2)])*amp                   # (1-H) lower rows
        Eh = np.concatenate([np.broadcast_to(zp, (len(al), 2, 4)), Xl@zp], 1)*t[:, None, None]
        Ep = np.concatenate([-np.conj(np.swapaxes(Xl, 1, 2))@zm,
                             np.broadcast_to(zm, (len(al), 2, 4))], 1)*t[:, None, None]
        left = Ep.conj().reshape(-1, 4).T                     # sum over aliases and the fine index
        for kind in (0, 1):
            out[kind, i] = left@(inner(ql, kind)@Eh).reshape(-1, 4)
    return norm2(n, out[0]), norm2(n, out[1])


for j in (1, 4):
    rows = dict(zip((0, 1), zip(*[transferred(L, 6, j) for L in (3, 5, 7, 9)])))
    for kind in (1, 0):
        print("average power", j, "order", kind+1, ["%.4g" % x for x in rows[kind]], flush=True)
    good = [x*L for x, L in zip(rows[1], (3, 5, 7, 9))]
    ok("(2): L times the norm stays bounded", max(good) < 1.6*min(good), good)
    ok("control: without the first moment there is no gain 1/L",
       rows[0][-1]*9 > 1.8*rows[0][0]*3, rows[0])

# (3): the path expansion of T_z - 1 - z.grad, as exact multisets of shifts
def add(P, k, c):
    P[k] = P.get(k, 0)+c
    if P[k] == 0:
        del P[k]


for _ in range(400):
    z = rng.integers(-3, 4, size=4)
    steps = [(m, int(np.sign(z[m]))) for m in range(4) for _ in range(abs(z[m]))]
    rng.shuffle(steps)
    left = {}
    add(left, tuple(z), 1)
    add(left, (0,)*4, -1)
    for m in range(4):
        e = tuple(int(i == m) for i in range(4))
        add(left, e, -int(z[m])) if z[m] else None
        add(left, (0,)*4, int(z[m])) if z[m] else None
    right, terms, pos = {}, 0, np.zeros(4, int)
    for m, s in steps:
        base = pos if s > 0 else pos-np.eye(4, dtype=int)[m]
        # path from 0 to base, one second difference per step
        q = np.zeros(4, int)
        for mu in range(4):
            for _ in range(abs(int(base[mu]))):
                t = int(np.sign(base[mu]))
                o = q if t > 0 else q-np.eye(4, dtype=int)[mu]
                for d1 in (0, 1):
                    for d2 in (0, 1):
                        k = o+d1*np.eye(4, dtype=int)[mu]+d2*np.eye(4, dtype=int)[m]
                        add(right, tuple(int(v) for v in k), s*t*(-1)**(d1+d2))
                ok("shift length", np.abs(o).sum() <= 2*np.abs(z).sum()+2)
                terms += 1
                q = q+t*np.eye(4, dtype=int)[mu]
        pos = pos+s*np.eye(4, dtype=int)[m]
    ok("(3) is this sum of second differences", {k: v for k, v in left.items() if v} == right)
    ok("at most |z|^2 terms", terms <= np.abs(z).sum()**2, (z, terms))
for L in (3, 9, 27):
    for z in range(L+1, 40*L):
        ok("large displacements", L*(1+z/L)**2+L+z <= 6*z*z/L)
print(count, "checks passed")
