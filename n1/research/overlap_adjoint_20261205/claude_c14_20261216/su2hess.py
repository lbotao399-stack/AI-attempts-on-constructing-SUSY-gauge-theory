"""Riemannian Hessian of S(U) = sum_p Phi(theta_p) on SU(2)^{interior links} (Dirichlet box), left-trivialised
directions U_e -> exp(i t xi_e.sigma) U_e, |xi|^2 = geodesic metric of the unit 3-sphere.
Exact per-plaquette formula (gaussian_domination_gauge.md, Prop 1.1):
 Hess_p(xi) = Phi''(n.alpha)^2 + Phi' cot(theta) |alpha_perp|^2 - 2 Phi' n.c,
 B_1 = xi_1, B_2 = Ad(U_1)xi_2, B_3 = -Ad(U_1U_2U_3^+)xi_3, B_4 = -Ad(U_p)xi_4, alpha = sum B_k, c = sum_{k<l} B_k x B_l.
Author: Claude Opus 5.5."""
import numpy as np, scipy.sparse as sp
from lattice import setup
SIG = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
def expm_su2(v):
    v = np.asarray(v, float); th = np.linalg.norm(v)
    if th < 1e-300: return np.eye(2, dtype=complex)
    n = v / th
    return np.cos(th) * np.eye(2) + 1j * np.sin(th) * np.einsum('i,ijk->jk', n, SIG)
def cross_mat(n):
    return np.array([[0, -n[2], n[1]], [n[2], 0, -n[0]], [-n[1], n[0], 0]])
def Ad_trace(U):
    """rotation R with U (v.sigma) U^+ = (R v).sigma (definition; slow)"""
    return np.real(np.array([[0.5 * np.trace(SIG[a] @ U @ SIG[b] @ U.conj().T) for b in range(3)] for a in range(3)]))
def Ad(U):
    """same as Ad_trace via quaternion U = q0 + i q.sigma: R = (q0^2-|q|^2) 1 + 2 q q^T - 2 q0 [q]_x"""
    q0 = U[0, 0].real; q = np.array([U[0, 1].imag, U[0, 1].real, U[0, 0].imag])
    return (q0 * q0 - q @ q) * np.eye(3) + 2 * np.outer(q, q) - 2 * q0 * cross_mat(q)
def angle_axis(U):
    c = np.clip(np.real(np.trace(U)) / 2, -1, 1); th = np.arccos(c)
    s = np.array([np.imag(np.trace(SIG[a] @ U)) / 2 for a in range(3)])   # = sin(th) n
    ns = np.linalg.norm(s)
    n = s / ns if ns > 1e-14 else np.array([0., 0., 1.])
    return th, n

class Box:
    def __init__(self, L):
        self.g = g = setup(L)
        self.pos = {l: i for i, l in enumerate(g['ilinks'])}
        self.nl = len(g['ilinks'])
        self.vpos = {v: i for i, v in enumerate(g['ivert'])}
    def field_identity(self):
        return {}
    def link(self, U, l):
        return U.get(l, np.eye(2, dtype=complex))
    def plaq_data(self, U):
        out = []
        for (x, mu, nu, ls) in self.g['plaqs']:
            U1, U2, U3, U4 = (self.link(U, l) for l in ls)
            Up = U1 @ U2 @ U3.conj().T @ U4.conj().T
            Js = [np.eye(3), Ad(U1), -Ad(U1 @ U2 @ U3.conj().T), -Ad(Up)]
            out.append((ls, Up, Js))
        return out
    def hessian(self, U, dphi, d2phi):
        """dphi(th), d2phi(th): derivatives of Phi. returns sparse 3nl x 3nl, plus alpha-map Dc (3np x 3nl), thetas"""
        R, C, V = [], [], []; Rc, Cc, Vc = [], [], []; ths = []
        for k, (ls, Up, Js) in enumerate(self.plaq_data(U)):
            th, n = angle_axis(Up); ths.append(th)
            p1, p2 = dphi(th), d2phi(th)
            cot = (p2 if th < 1e-9 else p1 / np.tan(th))
            Q = p2 * np.outer(n, n) + cot * (np.eye(3) - np.outer(n, n))
            X = -cross_mat(n)            # n.(a x b) = a^T X b
            idx = [(self.pos[l] if l in self.pos else None) for l in ls]
            for a in range(4):
                if idx[a] is None: continue
                for i in range(3):
                    Rc.append(3 * k + i); Cc.append(3 * idx[a] + np.arange(3)); Vc.append(Js[a][i])
                for b in range(4):
                    if idx[b] is None: continue
                    blk = Js[a].T @ Q @ Js[b]
                    if a < b: blk = blk - p1 * Js[a].T @ X @ Js[b]
                    if a > b: blk = blk - p1 * Js[a].T @ X.T @ Js[b]
                    for i in range(3):
                        R.append(np.full(3, 3 * idx[a] + i)); C.append(3 * idx[b] + np.arange(3)); V.append(blk[i])
        N = 3 * self.nl
        H = sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(N, N))
        Rc = np.repeat(np.array(Rc), 3)
        Dc = sp.csr_matrix((np.concatenate(Vc), (Rc, np.concatenate(Cc))), shape=(3 * len(ths), N))
        return (H + H.T) / 2, Dc, np.array(ths)
    def gauge_map(self, U, verts=None):
        """xi_e = g(x) - Ad(U_e) g(y) for vertices in verts (default interior)."""
        g = self.g; verts = g['ivert'] if verts is None else verts
        vp = {v: i for i, v in enumerate(verts)}
        R, C, V = [], [], []
        for l, i in self.pos.items():
            s, mu = divmod(l, 4); x = g['sites'][s]; y = g['idx'](x + g['E'][mu])
            if s in vp:
                for a in range(3): R.append(3 * i + a); C.append(3 * vp[s] + a); V.append(1.0)
            if y in vp:
                A_ = Ad(self.link(U, l))
                for a in range(3):
                    for b in range(3): R.append(3 * i + a); C.append(3 * vp[y] + b); V.append(-A_[a, b])
        return sp.csr_matrix((V, (R, C)), shape=(3 * self.nl, 3 * len(verts)))
    def action(self, U, phi):
        return sum(phi(angle_axis(Up)[0]) for (_, Up, _) in self.plaq_data(U))
