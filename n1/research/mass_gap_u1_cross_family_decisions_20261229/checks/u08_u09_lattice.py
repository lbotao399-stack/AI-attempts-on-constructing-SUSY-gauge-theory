"""Independent check of the finite inequalities of PR 1649 on a genuine adjoint SU(2) overlap operator.
2^4 sites, links from trivial to fully random. The physical seams are antiperiodic; there every height is
large at this size, so periodic seams are added only to obtain small heights and an exact kernel. Own code; no import from the packet."""
import itertools, sys, time
import numpy as np
rng = np.random.default_rng(1649)
s0, sx, sy, sz = np.eye(2), np.array([[0,1],[1,0]],complex), np.array([[0,-1j],[1j,0]]), np.diag([1.,-1.]).astype(complex)
g = [np.kron(sy, s) for s in (sx, sy, sz)] + [np.kron(sx, s0)]
gam = g[0] @ g[1] @ g[2] @ g[3]
Lside, V, dim = 2, 16, 192
sites = list(itertools.product(range(2), repeat=4)); idx = {x: i for i, x in enumerate(sites)}
# spin charge: C g C^-1 = -g^T, unitary and skew
for c in (g[1] @ g[3], g[0] @ g[2], g[1] @ g[3] @ gam, g[0] @ g[2] @ gam):
    if all(np.allclose(c @ x @ np.linalg.inv(c), -x.T) for x in g) and np.allclose(c, -c.T): break
else: raise SystemExit('no charge matrix')
C = np.kron(np.kron(np.eye(V), c), np.eye(3)); Ci = np.linalg.inv(C)
G = np.kron(np.kron(np.eye(V), gam), np.eye(3))

def adj(eps):
    w = rng.normal(size=3)
    if eps is None: q = rng.normal(size=4)
    else: q = np.concatenate([[1.], eps * w])
    q /= np.linalg.norm(q); a, b, c_, d = q
    return np.array([[a*a+b*b-c_*c_-d*d, 2*(b*c_-a*d), 2*(b*d+a*c_)],
                     [2*(b*c_+a*d), a*a-b*b+c_*c_-d*d, 2*(c_*d-a*b)],
                     [2*(b*d-a*c_), 2*(c_*d+a*b), a*a-b*b-c_*c_+d*d]])

def overlap(eps, seam):
    W = np.zeros((dim, dim), complex)
    for i, x in enumerate(sites):
        W[12*i:12*i+12, 12*i:12*i+12] += (4 - 1.) * np.eye(12)
        for mu in range(4):
            y = list(x); y[mu] = (x[mu] + 1) % 2; j = idx[tuple(y)]
            u = adj(eps) * (seam if x[mu] == 1 else 1)
            W[12*i:12*i+12, 12*j:12*j+12] -= np.kron((np.eye(4) - g[mu]) / 2, u)
            W[12*j:12*j+12, 12*i:12*i+12] -= np.kron((np.eye(4) + g[mu]) / 2, u.T)
    H = G @ W; H = (H + H.conj().T) / 2
    e, v = np.linalg.eigh(H)
    return (np.eye(dim) + G @ (v * np.sign(e)) @ v.conj().T) / 2, abs(e).min()

def matchings(l):
    if not l: yield (); return
    for k in range(1, len(l)):
        for r in matchings(l[1:k] + l[k+1:]): yield ((l[0], l[k]),) + r

def sign(p):
    q = [i for e in p for i in e]
    return (-1) ** sum(q[a] > q[b] for a in range(len(q)) for b in range(a+1, len(q)))

def pf(A):
    n = len(A)
    if n == 0: return 1.
    return sum((-1) ** (k-1) * A[0, k] * pf(np.delete(np.delete(A, [0, k], 0), [0, k], 1)) for k in range(1, n))

N = np.linalg.norm
top = dict(gw=0., skew=0., energy=0., recover=0., window=0., whole=0., envelope=0., finite7=0., read=0., zero=0.)
t0, info = time.time(), []
CASES = {'a': ((.05, -1), (.8, -1), (None, -1), (None, -1)), 'p': ((0., 1), (.02, 1), (.15, 1), (.4, 1))}[sys.argv[1]]
for eps, seam in CASES:
    D, gapw = overlap(eps, seam); I = np.eye(dim)
    top['gw'] = max(top['gw'], abs(D + D.conj().T - 2 * D.conj().T @ D).max())
    top['skew'] = max(top['skew'], abs(C @ D + (C @ D).T).max())
    e, Q = np.linalg.eigh(D.conj().T @ D); h = np.sqrt(np.clip(e, 0, None)); h[h < 1e-7] = 0
    cells = np.concatenate([[0], np.where(np.diff(h) > 1e-7)[0] + 1, [dim]])
    hs = [h[a:b].mean() for a, b in zip(cells, cells[1:])]
    info.append((eps, seam, round(float(gapw), 3), float(f'{h[0]:.2e}'), float(f'{h[11]:.2e}'), len(hs)))
    if gapw < 1e-3: continue
    for m in (.5, 1e-2, 1e-4):
        Dm = m * I + (1 - m) * D; Di = np.linalg.inv(Dm); K = (I - D) @ Di
        A = [Q[:, a:b] @ (Q[:, a:b].conj().T @ (Di @ Ci)) for a, b in zip(cells, cells[1:])]
        A = np.array(A)
        # rows concentrated on the lowest heights make the bounds hard to satisfy
        def row(chi=None, low=False):
            f = rng.normal(size=dim) + 1j * rng.normal(size=dim)
            if low: f = Q[:, :8] @ (Q[:, :8].conj().T @ f); f = f.conj()
            if chi: f = f @ (I + chi * G) / 2
            return f / N(f)
        for low in (False, True):
            f = row(1, low); u = row(-1, low)
            top['energy'] = max(top['energy'], abs(N(f @ Di)**2 / (N(f)**2 + (1-m*m) * N(f @ K)**2) - 1))
            for v in (u, (f.conj() @ D @ G)):           # the second choice is close to the extremal partner
                v = v @ (I - G) / 2; v = v / N(v)
                ent = np.abs(np.einsum('i,cij,j->c', f, A, v))
                for q in [x for x in hs[:6] if x > 1e-12] + [.1, .5, 1.]:
                    s = sum(x for x, c_ in zip(ent, hs) if c_ <= q)
                    top['window'] = max(top['window'], s / ((1-m) * q * N(f @ Di) * N(v @ Di)))
                top['whole'] = max(top['whole'], ent.sum() / (N(f @ Di) * N(v)))
            fp = f.conj() @ C.T                          # partner row, same chirality
            val = f @ K @ Ci @ fp
            top['read'] = max(top['read'], abs(abs(val) - m * N(f @ K)**2) / (m * N(f @ K)**2))
            if h[0] > 1e-6:                              # with a kernel the word vanishes by counting, not here
                K0 = (I - D) @ np.linalg.inv(D)
                top['zero'] = max(top['zero'], abs(f @ K0 @ Ci @ fp) / N(f @ K0))
            for r in (1, 2, 3):
                z = np.array([row(rng.choice([1, -1]), low) for _ in range(2*r)])
                zp = z.copy()
                for j in rng.choice(2*r, size=rng.integers(1, 2*r+1), replace=False):
                    zp[j] = zp[j] * rng.choice([0, 1]) + rng.choice([1, .1]) * row(None, low)
                R = max(N(z, axis=1).max(), N(zp, axis=1).max())
                X = np.einsum('ai,cij,bj->cab', z, A, z); Y = np.einsum('ai,cij,bj->cab', zp, A, zp)
                tot, var = 0., 0.
                for p in matchings(tuple(range(2*r))):
                    xs = [X[:, a, b] for a, b in p]; ys = [Y[:, a, b] for a, b in p]
                    px, py = xs[0], ys[0]
                    for a, b in zip(xs[1:], ys[1:]):
                        px, py = np.multiply.outer(px, a), np.multiply.outer(py, b)
                    tot += sign(p) * px.sum(); var += np.abs(px - py).sum()     # finest cells, pairing visible
                W0 = z @ Di @ Ci @ z.T
                top['recover'] = max(top['recover'], abs(tot - pf(W0)) / (1 + np.prod([N(q @ Di) for q in z])))
                F = [N((a-b) @ Di) for a, b in zip(z, zp)]
                df = {1: 1, 2: 3, 3: 15}[r]
                top['envelope'] = max(top['envelope'], var / (df * R * (R*R/m)**(r-1) * sum(F)))
                top['finite7'] = max(top['finite7'], var / (df * r * 2 * R * max(F) * (2*R*R/m)**(r-1)))
print('field strength, seam, Wilson gap, heights number 1 and 12, distinct heights:', *info, sep='\n  ')
for k, v in top.items(): print(f'{k:9s} {v:.3e}')
assert top['gw'] < 1e-9 and top['skew'] < 1e-9 and top['energy'] < 1e-8 and top['recover'] < 1e-8
assert top['read'] < 1e-6 and top['zero'] < 1e-8
assert max(top[k] for k in ('window', 'whole', 'envelope', 'finite7')) <= 1 + 1e-9
print(f'PASS {time.time()-t0:.0f}s')
