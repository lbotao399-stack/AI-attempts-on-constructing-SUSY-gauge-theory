"""Shared lattice helpers (Author: Claude Opus 5.5). Box B = {0..L}^4 embedded in torus Z_n^4, n = L+3.
Link (x,mu): x -> x+mu. Interior link: at least one endpoint in the interior {1..L-1}^4.
Plaquette (x;mu<nu): links (x,mu),(x+mu,nu),(x+nu,mu)^-1,(x,nu)^-1."""
import numpy as np
import scipy.sparse as sp

def setup(L):
    n = L + 3
    idx = lambda x: ((x[0] % n) * n + x[1] % n) * n * n + (x[2] % n) * n + x[3] % n
    sites = np.array(np.meshgrid(*[np.arange(n)] * 4, indexing='ij')).reshape(4, -1).T
    inbox = np.all(sites <= L, axis=1)
    interior = np.all((sites >= 1) & (sites <= L - 1), axis=1)
    V = n ** 4
    E = np.eye(4, dtype=int)
    lid = lambda x, mu: 4 * idx(x) + mu
    # interior links
    ilinks = []
    for s in np.nonzero(inbox)[0]:
        x = sites[s]
        for mu in range(4):
            y = x + E[mu]
            if y[mu] > L:
                continue
            if interior[s] or interior[idx(y)]:
                ilinks.append(lid(x, mu))
    ilinks = np.array(sorted(ilinks))
    ivert = np.nonzero(interior)[0]
    # plaquettes containing an interior link (all lie in B)
    iset = set(ilinks.tolist())
    plaqs = []
    for s in np.nonzero(inbox)[0]:
        x = sites[s]
        for mu in range(4):
            for nu in range(mu + 1, 4):
                if x[mu] + 1 > L or x[nu] + 1 > L:
                    continue
                ls = [lid(x, mu), lid(x + E[mu], nu), lid(x + E[nu], mu), lid(x, nu)]
                if any(l in iset for l in ls):
                    plaqs.append((x.copy(), mu, nu, ls))
    return dict(L=L, n=n, V=V, idx=idx, lid=lid, sites=sites, inbox=inbox, interior=interior,
                ilinks=ilinks, ivert=ivert, plaqs=plaqs, E=E)

def scalar_ops(g):
    """curl (plaq x all links of torus), grad d (all links x all sites), restricted to interior links/vertices."""
    n, V, lid, idx, E = g['n'], g['V'], g['lid'], g['idx'], g['E']
    nl = 4 * V
    rows, cols, vals = [], [], []
    for k, (x, mu, nu, ls) in enumerate(g['plaqs']):
        for l, sgn in zip(ls, (1, 1, -1, -1)):
            rows.append(k); cols.append(l); vals.append(sgn)
    curl = sp.csr_matrix((vals, (rows, cols)), shape=(len(g['plaqs']), nl))
    rows, cols, vals = [], [], []
    for s in range(V):
        x = g['sites'][s]
        for mu in range(4):
            rows += [4 * s + mu, 4 * s + mu]; cols += [idx(x + E[mu]), s]; vals += [1, -1]
    d = sp.csr_matrix((vals, (rows, cols)), shape=(nl, V))
    Pl = sp.identity(nl, format='csr')[g['ilinks']]
    Pv = sp.identity(V, format='csr')[g['ivert']]
    return curl, d, Pl, Pv

def lap1_torus(n):
    """-Delta on 1-forms (componentwise scalar Laplacian) on torus Z_n^4, link index 4*site+mu."""
    V = n ** 4
    sites = np.array(np.meshgrid(*[np.arange(n)] * 4, indexing='ij')).reshape(4, -1).T
    idx = lambda x: ((x[:, 0] % n) * n + x[:, 1] % n) * n * n + (x[:, 2] % n) * n + x[:, 3] % n
    rows, cols, vals = [], [], []
    base = np.arange(V)
    for nu in range(4):
        for s in (1, -1):
            sh = sites.copy(); sh[:, nu] += s
            nb = idx(sh)
            for mu in range(4):
                rows.append(4 * base + mu); cols.append(4 * nb + mu); vals.append(-np.ones(V))
    rows.append(np.arange(4 * V)); cols.append(np.arange(4 * V)); vals.append(8 * np.ones(4 * V))
    return sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(4 * V, 4 * V))
