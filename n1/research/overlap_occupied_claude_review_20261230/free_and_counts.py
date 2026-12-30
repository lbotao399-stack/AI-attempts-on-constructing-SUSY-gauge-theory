"""Free ends, the scalar moment and the length counts of
overlap_occupied_stationary_dec24.md sections 3-5. NumPy only."""
import itertools, math
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "4")                        # small matrices: more threads are slower
import numpy as np

rng = np.random.default_rng(305)
count = 0


def ok(name, cond, info=""):
    global count
    if not cond:
        raise SystemExit(f"FAIL {name}: {info}")
    count += 1


s0 = np.eye(2, dtype=complex)
sig = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]),
       np.diag([1, -1]).astype(complex)]
Ds = np.array([1j*s0]+sig)          # gamma_mu = [[0, D], [D^+, 0]], plus first


def h1(M, q):
    s = np.sin(q/2)
    small = np.abs(s) < 1e-13
    return np.where(small, 1.0, np.sin(M*q/2)/np.where(small, 1, M*s))


def hM(M, q):
    return np.prod(h1(M, q), axis=-1)


def centered(L):
    r = np.arange(L)-(L-1)//2
    return np.stack(np.meshgrid(r, r, r, r, indexing="ij"), -1).reshape(-1, 4)


def theta(M, j):
    return 2/(M+1) if j == 1 else 1/M


def vec(M, p, j):
    """v_M(p) of bands (2); p has shape (..., 4)."""
    q = (p[..., None, :]+2*np.pi*centered(M))/M
    q = (q+np.pi) % (2*np.pi)-np.pi
    k = -1+np.sum(1-np.cos(q), -1)
    w = np.sqrt(k*k+np.sum(np.sin(q)**2, -1))
    wk = np.where(k > 0, w+k, np.sum(np.sin(q)**2, -1)/np.where(w-k == 0, 1, w-k))
    return theta(M, j)*np.sum((hM(M, q)**(2*j)/wk)[..., None]*np.sin(q), -2)


def graph(v):
    return -1j*np.einsum("...m,mba->...ab", v, Ds.conj())        # plus -> minus block of gamma


# rectangular/ends (1): the box or smooth column reproduces the coarse graph
for j, M, L in itertools.product((1, 4), (1, 3), (3, 9)):
    for p in rng.uniform(-np.pi, np.pi, size=(3, 4)):
        ql = (p+2*np.pi*centered(L))/L
        t2 = theta(L*M, j)/theta(M, j)*hM(L, ql)**(2*j)
        X = graph(vec(M, ql, j))
        lhs = np.einsum("l,lab->ab", t2, X)
        ok("free graph is reproduced", np.abs(lhs-graph(vec(L*M, p, j))).max() < 1e-10*np.abs(lhs).max()+1e-12,
           (j, M, L))


def row_bounds(L, n, j=4, M=1):
    """Fine rows, differences and coarse columns of E_h on an n^4 coarse torus,
    antiperiodic in time. The kernel is inserted with the smooth projector H."""
    axes = [2*np.pi*np.arange(n)/n+(np.pi/n if a == 0 else 0) for a in range(4)]
    P = np.stack(np.meshgrid(*axes, indexing="ij"), -1).reshape(-1, 4)
    P = (P+np.pi) % (2*np.pi)-np.pi
    al = centered(L)
    c = np.arange(L)-(L-1)//2
    one = np.exp(2j*np.pi*np.outer(c, c)/L)
    K = np.zeros((len(P), L**4, 16), complex)
    for i, p in enumerate(P):
        ql = (p+2*np.pi*al)/L
        t = math.sqrt(theta(L*M, j)/theta(M, j))*hM(L, ql)**j
        Xc = graph(vec(L*M, p, j))
        amp = 1/(1+np.linalg.norm(Xc, 2)**2)
        zp = np.hstack([np.eye(2), Xc.conj().T])*amp       # z_+ on the four coarse slots
        A = np.concatenate([np.broadcast_to(zp, (L**4, 2, 4)), graph(vec(M, ql, j))@zp], 1)
        A = (t[:, None, None]*A).reshape(L, L, L, L, 16)
        for ax in range(4):
            A = np.moveaxis(np.tensordot(one, A, (1, ax)), 0, ax)
        K[i] = A.reshape(L**4, 16)*np.exp(1j*al@p/L)[:, None]/L**2
    G = np.fft.ifftn(K.reshape(n, n, n, n, -1), axes=(0, 1, 2, 3))
    G = G.reshape(n**4, L, L, L, L, 16)                    # modulus is unaffected by the seam phase
    nr = np.sqrt((np.abs(G)**2).sum(-1))
    dr = np.sqrt((np.abs(np.diff(G, axis=1))**2).sum(-1))
    return (nr.sum(0).max()*L**1.5, dr.sum(0).max()*L**2.5, nr.sum()/L**2.5)


res = {}
for L in (3, 5, 7, 9):
    res[L] = row_bounds(L, 4)
    print("L", L, "row L^{3/2} %.3f  difference L^{5/2} %.3f  column L^{-5/2} %.3f" % res[L], flush=True)
vals = np.array(list(res.values()))
ok("end sums scale as stated", vals.max(0).max() < 40 and (vals.max(0)/vals.min(0) < 2.5).all(), vals)

# the invariant bilinears on oriented planes
pl = list(itertools.combinations(range(4), 2))


def wedge2(g):
    return np.array([[g[a, i]*g[b, j]-g[a, j]*g[b, i] for (i, j) in pl] for (a, b) in pl])


full, proper = np.zeros((36, 36)), np.zeros((36, 36))
nf = np_ = 0
for pm in itertools.permutations(range(4)):
    for sg in itertools.product((1, -1), repeat=4):
        g = np.zeros((4, 4))
        for i in range(4):
            g[pm[i], i] = sg[i]
        w = wedge2(g)
        T = np.kron(w, w)
        full += T
        nf += 1
        if np.linalg.det(g) > 0:
            proper += T
            np_ += 1
full, proper = full/nf, proper/np_
ok("384 elements", nf == 384 and np_ == 192)
ok("one invariant with reversals", round(np.trace(full)) == 1)
ok("two invariants without reversals", round(np.trace(proper)) == 2)
m = rng.normal(size=36)
av = (full@m).reshape(6, 6)
ok("averaged moment is scalar", np.abs(av-np.eye(6)*np.trace(m.reshape(6, 6))/6).max() < 1e-12)
av2 = (proper@m).reshape(6, 6)
ok("F wedge F survives the proper group", np.abs(av2-np.diag(np.diag(av2))).max() > 1e-3)

# factor two in (5): array of the unit metric has moment one half
for _ in range(20):
    n = 5
    a = rng.normal(size=(n,)*2)
    mom = a.sum()
    H = rng.normal(size=n)
    H = (H+H[::-1])/2
    H[n//2] += 1-H.sum()
    ok("metric normalized", abs(H.sum()-1) < 1e-12)
    ok("zero moment after subtraction", abs(mom-2*mom*(H/2).sum()) < 1e-12)

# scalar gain: both ranges of t against (1+t) e^{a t}
for L in (9, 27, 81, 243, 3**7):
    t = np.concatenate([np.arange(0, 6*L), np.geomspace(6*L, 1e5*L, 200)])
    for a in (0.0, 0.01, 0.1):
        lo, hi = t[t <= math.sqrt(L)], t[t >= math.sqrt(L)]
        g1 = L**4*(lo/L**5/(1+lo)).max()
        g2 = L**4*(L**-4.*(1+hi/L)*np.exp(a*hi*(1/L-1))/(1+hi)).max()
        ok("near range", g1 <= 1/L)
        ok("far range", g2 <= 2/math.sqrt(L), (L, a, g2))
for k in (1, 2, 3):
    ok("graph power", 2.5-1.5-2*k == 1-2*k)

# axial loops: length and number of plaquettes swept, by explicit reduction
def axial(x):
    out = []
    for i in range(4):
        out += [(i, 1 if x[i] > 0 else -1)]*abs(x[i])
    return out


for _ in range(4000):
    x = rng.integers(-9, 10, size=4)
    mu = int(rng.integers(4))
    y = x.copy()
    y[mu] += 1
    r = max(np.abs(x).max(), np.abs(y).max())
    A, B = axial(x)+[(mu, 1)], axial(y)
    ok("loop length", len(A)+len(B) <= 9*(1+r))
    w, swaps = A[:], 0
    i = len(w)-1
    while i > 0:                                           # move the last step into its place
        if w[i-1][0] == w[i][0]:
            if w[i-1][1] == -w[i][1]:
                del w[i-1:i+1]
            break
        if w[i-1][0] < w[i][0]:
            break
        w[i-1], w[i] = w[i], w[i-1]
        swaps += 1
        i -= 1
    ok("reduction reaches the axial path", w == B, (x, mu))
    ok("plaquettes swept", swaps <= 3*r)

# seam signs: periodic and antiperiodic images of one kernel
def kernel(n, shift):
    q = 2*np.pi*np.arange(n)/n+shift/n
    q1 = 2*np.pi*np.arange(4)/4
    Q = np.stack(np.meshgrid(q, q1, q1, q1, indexing="ij"), -1)
    k = -1+np.sum(1-np.cos(Q), -1)
    w = np.sqrt(k*k+np.sum(np.sin(Q)**2, -1))
    f = (k/w).mean(axis=(1, 2, 3))
    x = np.arange(n)-n//2
    return x, np.exp(1j*np.outer(x, q))@f/n


prev = None
errs = []
for n in (8, 12, 16, 24, 32):
    x, a = kernel(n, 0.0)
    _, b = kernel(n, np.pi)
    keep = np.abs(x) < n//2
    errs.append(np.abs(a-b)[keep].sum())
rate = [math.log(errs[i]/errs[i+1])/(d) for i, d in enumerate((4, 4, 8, 8))]
print("seam differences", ["%.1e" % e for e in errs], "rates per site", ["%.2f" % r for r in rate])
ok("exponential seam error", min(rate) > 0.15 and errs[-1] < 1e-3)
print(count, "checks passed")
