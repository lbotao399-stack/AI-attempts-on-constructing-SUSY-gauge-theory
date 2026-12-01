"""Finite replay for 15_majorana_block.md (Issue #85, october-recovery).

Majorana block map on centred odd blocks B(X) = L X + {-(L-1)/2..(L-1)/2}^4:
    (Q psi)(X) = L^-2 sum_{x in B(X)} Pi(X <- x; U) psi_x,
Pi = average over all shortest lattice paths from L X to x of the adjoint transports,
each temporal seam crossing carrying the factor -1.

Index order of the full fermion space: ((site * 3 + colour) * 4 + spin).
Time is the direction mu = 0 (gamma_0 = diag(1,1,-1,-1)).

Run:  python3 -I -B verify_majorana_block.py      (numpy only, fixed seeds)
Writes majorana_block_verification.json next to this file.
These are finite numerical checks of the statements of the note, not proofs.
"""

import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

SEED = 20261125
TOL = 2e-9
# The Accelerate BLAS used by numpy on macOS sets spurious floating-point flags in matmul/slogdet;
# they are silenced here and every matrix that enters an assertion is checked to be finite instead.
np.seterr(divide="ignore", over="ignore", invalid="ignore")

# ----------------------------------------------------------------------------- spin matrices
PAULI = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
ZERO2 = np.zeros((2, 2), complex)
GAMMA = [np.diag([1, 1, -1, -1]).astype(complex)] + [np.block([[ZERO2, 1j * s], [-1j * s, ZERO2]]) for s in PAULI]
EPS = 1j * PAULI[1]
C4 = np.block([[ZERO2, EPS], [EPS, ZERO2]])
G5 = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]
BCONJ = C4 @ G5                      # B gamma_mu B^-1 = conj(gamma_mu), B^T C B = C
I4 = np.eye(4, dtype=complex)


def nrm(a):
    assert np.all(np.isfinite(a))
    return float(np.max(np.abs(a))) if a.size else 0.0


# ----------------------------------------------------------------------------- Pfaffians
def pf_dense(a):
    """Pfaffian of a complex antisymmetric matrix by pivoted Parlett-Reid elimination.
    Returns (phase, log|Pf|) with Pf = phase * exp(log|Pf|)."""
    a = np.array(a, dtype=complex)
    n = a.shape[0]
    assert n % 2 == 0
    phase, logabs = 1.0 + 0j, 0.0
    for k in range(0, n - 1, 2):
        kp = k + 1 + int(np.argmax(np.abs(a[k, k + 1:])))
        if kp != k + 1:
            a[[k + 1, kp], :] = a[[kp, k + 1], :]
            a[:, [k + 1, kp]] = a[:, [kp, k + 1]]
            phase = -phase
        piv = a[k, k + 1]
        if piv == 0:
            return 0.0 + 0j, -math.inf
        phase *= piv / abs(piv)
        logabs += math.log(abs(piv))
        if k + 2 < n:
            row_a = a[k, k + 2:].copy()
            row_b = a[k + 1, k + 2:].copy()
            a[k + 2:, k + 2:] += (np.outer(row_b, row_a) - np.outer(row_a, row_b)) / piv
    return phase, logabs


def pf_blocked(a, bs=96):
    """Pf([[A,B],[-B^T,D]]) = Pf(A) Pf(D + B^T A^-1 B), leading blocks of size bs, no pivoting between
    blocks (every leading block is asserted to be well conditioned)."""
    a = np.array(a, dtype=complex)
    n = a.shape[0]
    phase, logabs = 1.0 + 0j, 0.0
    k = 0
    while k < n:
        b = min(bs, n - k)
        a11 = a[k:k + b, k:k + b]
        assert np.linalg.cond(a11) < 1e6
        ph, la = pf_dense(a11)
        phase *= ph
        logabs += la
        if k + b < n:
            a12 = a[k:k + b, k + b:]
            a[k + b:, k + b:] += a12.T @ np.linalg.solve(a11, a12)
        k += b
    return phase, logabs


def slogdet(a):
    with np.errstate(all="ignore"):
        sign, logabs = np.linalg.slogdet(a)
    return complex(sign), float(logabs)


# ----------------------------------------------------------------------------- lattice
class Lattice:
    def __init__(self, shape, block, seam):
        """shape: fine sides (N_0..N_3); block: odd L >= 3; seam: None or (axis, tau):
        the links (x, axis) with x_axis = tau carry the factor -1."""
        self.N = np.array(shape, dtype=int)
        self.L = block
        self.h = (block - 1) // 2
        assert block % 2 == 1 and block >= 3 and all(s % block == 0 for s in shape)
        self.n = self.N // block
        self.V = int(np.prod(self.N))
        self.Vc = int(np.prod(self.n))
        self.sites = np.array(list(itertools.product(*[range(s) for s in self.N])), dtype=int)
        self.csites = np.array(list(itertools.product(*[range(s) for s in self.n])), dtype=int)
        self.seam = seam
        self.unit = np.eye(4, dtype=int)

    def idx(self, x):
        x = np.mod(np.asarray(x), self.N)
        return ((x[..., 0] * self.N[1] + x[..., 1]) * self.N[2] + x[..., 2]) * self.N[3] + x[..., 3]

    def cidx(self, x):
        x = np.mod(np.asarray(x), self.n)
        return ((x[..., 0] * self.n[1] + x[..., 1]) * self.n[2] + x[..., 2]) * self.n[3] + x[..., 3]

    def seam_signs(self):
        s = np.ones((self.V, 4))
        if self.seam is not None:
            axis, tau = self.seam
            s[self.sites[:, axis] == tau % self.N[axis], axis] = -1.0
        return s


def haar_su2(rng, size):
    q = rng.normal(size=(size, 4))
    q /= np.linalg.norm(q, axis=1, keepdims=True)
    return (q[:, 0, None, None] * np.eye(2) + 1j * sum(q[:, a + 1, None, None] * PAULI[a] for a in range(3)))


def near_identity_su2(rng, size, eps):
    th = eps * rng.normal(size=(size, 3))
    ang = np.linalg.norm(th, axis=1)
    unit = th / ang[:, None]
    return (np.cos(ang / 2)[:, None, None] * np.eye(2)
            + 1j * np.sin(ang / 2)[:, None, None] * sum(unit[:, a, None, None] * PAULI[a] for a in range(3)))


def adjoint(u):
    """Ad(u)_{ab} = (1/2) tr(sigma_a u sigma_b u^dagger); u of shape (..., 2, 2)."""
    out = np.zeros(u.shape[:-2] + (3, 3))
    ud = np.conj(np.swapaxes(u, -1, -2))
    for a in range(3):
        for b in range(3):
            out[..., a, b] = 0.5 * np.einsum("...ii->...", PAULI[a] @ u @ PAULI[b] @ ud).real
    return out


def gauge_field(lat, rng, kind):
    if kind == "identity":
        u = np.broadcast_to(np.eye(2, dtype=complex), (lat.V * 4, 2, 2)).copy()
    elif kind == "near_identity":
        u = near_identity_su2(rng, lat.V * 4, 0.2)
    else:
        u = haar_su2(rng, lat.V * 4)
    return u.reshape(lat.V, 4, 2, 2)


def link_field(lat, u):
    """W_{x,mu} = (seam sign) Ad(U_{x,mu}) in O(3)."""
    return lat.seam_signs()[:, :, None, None] * adjoint(u)


def shifts(lat, w):
    """(T_mu psi)(x) = W_{x,mu} psi(x + mu) on the site x colour space."""
    t = np.zeros((4, 3 * lat.V, 3 * lat.V))
    for mu in range(4):
        fwd = lat.idx(lat.sites + lat.unit[mu])
        for i in range(lat.V):
            j = fwd[i]
            t[mu, 3 * i:3 * i + 3, 3 * j:3 * j + 3] = w[i, mu]
    return t


def block_offsets(h):
    offs = [np.array(r) for r in itertools.product(range(-h, h + 1), repeat=4)]
    offs.sort(key=lambda r: int(np.abs(r).sum()))
    return offs


def block_average(lat, w):
    """Q on the site x colour space, (3 Vc) x (3 V).  Pi(X <- x) by the last-step recursion
    Pi(c <- x) = sum_mu (|r_mu| / |r|_1) Pi(c <- x - sgn(r_mu) e_mu) W_{x - sgn(r_mu) e_mu -> x}."""
    q = np.zeros((3 * lat.Vc, 3 * lat.V))
    offs = block_offsets(lat.h)
    for xi, xc in enumerate(lat.csites):
        c = lat.L * xc
        pi = {}
        for r in offs:
            length = int(np.abs(r).sum())
            x = c + r
            if length == 0:
                pi[tuple(r)] = np.eye(3)
            else:
                acc = np.zeros((3, 3))
                for mu in range(4):
                    if r[mu] == 0:
                        continue
                    s = 1 if r[mu] > 0 else -1
                    rp = r - s * lat.unit[mu]
                    link = w[lat.idx(c + rp), mu] if s > 0 else w[lat.idx(x), mu].T
                    acc += (abs(int(r[mu])) / length) * (pi[tuple(rp)] @ link)
                pi[tuple(r)] = acc
            j = int(lat.idx(x))
            q[3 * xi:3 * xi + 3, 3 * j:3 * j + 3] += pi[tuple(r)] / lat.L ** 2
    return q


def transport_bruteforce(lat, w, xc, r):
    """Average over all distinct shortest paths from L X to L X + r of the ordered link product."""
    steps = []
    for mu in range(4):
        steps += [(mu, 1 if r[mu] > 0 else -1)] * abs(int(r[mu]))
    paths = set(itertools.permutations(steps))
    acc = np.zeros((3, 3))
    for p in paths:
        z = lat.L * np.array(xc)
        m = np.eye(3)
        for mu, s in p:
            if s > 0:
                m = m @ w[lat.idx(z), mu]
                z = z + lat.unit[mu]
            else:
                z = z - lat.unit[mu]
                m = m @ w[lat.idx(z), mu].T
        acc += m
    return acc / len(paths), len(paths)


def dirac(t, m):
    n = t.shape[1]
    d = (m + 4.0) * np.eye(4 * n, dtype=complex)
    for mu in range(4):
        d -= 0.5 * (np.kron(t[mu], I4 - GAMMA[mu]) + np.kron(t[mu].T, I4 + GAMMA[mu]))
    return d


def lift(a):
    """site x colour operator -> full operator (trivial on spin)."""
    return np.kron(a, I4)


# ----------------------------------------------------------------------------- lattice symmetries
class Affine:
    """x -> R x + L a with R e_mu = eps[mu] e_{perm[mu]}."""

    def __init__(self, perm, eps, a):
        self.perm, self.eps, self.a = tuple(perm), tuple(eps), np.array(a, dtype=int)

    def act(self, lat, x):
        y = np.zeros_like(x)
        for mu in range(4):
            y[..., self.perm[mu]] = self.eps[mu] * x[..., mu]
        return np.mod(y + lat.L * self.a, lat.N)

    def act_coarse(self, lat, x):
        y = np.zeros_like(x)
        for mu in range(4):
            y[..., self.perm[mu]] = self.eps[mu] * x[..., mu]
        return np.mod(y + self.a, lat.n)

    def compatible(self, lat):
        return all(lat.N[self.perm[mu]] == lat.N[mu] for mu in range(4))

    def pull_links(self, lat, w, transpose):
        """(gamma^* W)_{x,mu} = W_{gamma x -> gamma x + R e_mu}; `transpose` inverts a link."""
        gx = self.act(lat, lat.sites)
        out = np.zeros_like(w)
        for mu in range(4):
            nu = self.perm[mu]
            if self.eps[mu] > 0:
                out[:, mu] = w[lat.idx(gx), nu]
            else:
                out[:, mu] = transpose(w[lat.idx(gx - lat.unit[nu]), nu])
        return out

    def site_matrix(self, lat):
        """(gamma^* psi)(x) = psi(gamma x)."""
        p = np.zeros((lat.V, lat.V))
        p[np.arange(lat.V), lat.idx(self.act(lat, lat.sites))] = 1.0
        return p

    def coarse_matrix(self, lat):
        p = np.zeros((lat.Vc, lat.Vc))
        p[np.arange(lat.Vc), lat.cidx(self.act_coarse(lat, lat.csites))] = 1.0
        return p

    def spin_matrix(self):
        """S with S (eps_nu gamma_{perm[nu]}) S^-1 = gamma_nu and S^T C S = C (sign of S arbitrary)."""
        rows = []
        for nu in range(4):
            g_in = self.eps[nu] * GAMMA[self.perm[nu]]
            rows.append(np.kron(np.eye(4), g_in.T) - np.kron(GAMMA[nu], np.eye(4)))   # vec(S g_in - gamma_nu S)
        _, sv, vh = np.linalg.svd(np.vstack(rows))
        assert sv[-1] < 1e-12 and sv[-2] > 1e-3
        s = vh[-1].conj().reshape(4, 4)
        scale = np.sum((s.T @ C4 @ s) * C4.conj()) / np.sum(np.abs(C4) ** 2)
        s = s / np.sqrt(scale)
        k = int(np.argmax(np.abs(s)))
        s = s * (np.abs(s.flat[k]) / s.flat[k]) if abs(s.flat[k].imag) < 1e-12 else s
        return s


def seam_gauge(lat, s_old, s_new):
    """sigma: sites -> {+1,-1} with s_new[x,mu] = sigma(x) s_old[x,mu] sigma(x+mu)."""
    sigma = np.zeros(lat.V)
    sigma[0] = 1.0
    stack = [0]
    fwd = [lat.idx(lat.sites + lat.unit[mu]) for mu in range(4)]
    while stack:
        i = stack.pop()
        for mu in range(4):
            j = int(fwd[mu][i])
            val = sigma[i] * s_old[i, mu] * s_new[i, mu]
            if sigma[j] == 0:
                sigma[j] = val
                stack.append(j)
    for mu in range(4):
        assert np.all(s_new[:, mu] == sigma * s_old[:, mu] * sigma[fwd[mu]])
    return sigma


# ----------------------------------------------------------------------------- exact kappa_L
def kappa_table(block):
    """kappa(l) = sum_x |x - c|_1 P_x(l), P_x(l) = fraction of shortest paths c -> x through the link l.
    Exact rational arithmetic; returns (max kappa, kappa of a central link, closed form L^3 (L^2-1)/8)."""
    h = (block - 1) // 2

    def multinomial(v):
        out, tot = 1, 0
        for k in v:
            tot += k
            out *= math.comb(tot, k)
        return out

    kappa = {}
    for y in itertools.product(range(-h, h + 1), repeat=4):
        ay = tuple(abs(k) for k in y)
        length = sum(ay)
        if length == 0:
            continue
        my = multinomial(ay)
        for r in itertools.product(*[range(k + 1) for k in ay]):
            mr = multinomial(r)
            for mu in range(4):
                if r[mu] + 1 > ay[mu]:
                    continue
                rest = tuple(ay[nu] - r[nu] - (1 if nu == mu else 0) for nu in range(4))
                weight = Fraction(length * mr * multinomial(rest), my)
                tail = tuple((1 if y[nu] > 0 else -1 if y[nu] < 0 else 0) * r[nu] for nu in range(4))
                key = (tail, mu, 1 if y[mu] > 0 else -1)
                kappa[key] = kappa.get(key, Fraction(0)) + weight
    central = kappa[((0, 0, 0, 0), 0, 1)]
    return max(kappa.values()), central, Fraction(block ** 3 * (block ** 2 - 1), 8)


# ----------------------------------------------------------------------------- checks
def spin_checks():
    out = {}
    out["C_plus_C^T"] = nrm(C4 + C4.T)
    out["C_real"] = nrm(C4.imag)
    out["C^2_plus_1"] = nrm(C4 @ C4 + I4)
    ci = np.linalg.inv(C4)
    out["C_gamma_C^-1_minus_gamma^T"] = [nrm(C4 @ g @ ci - g.T) for g in GAMMA]
    out["C_gamma_C^-1_plus_gamma^T"] = [nrm(C4 @ g @ ci + g.T) for g in GAMMA]
    out["gamma_hermitian"] = max(nrm(g - g.conj().T) for g in GAMMA)
    out["clifford"] = max(nrm(GAMMA[a] @ GAMMA[b] + GAMMA[b] @ GAMMA[a] - 2 * (a == b) * I4)
                          for a in range(4) for b in range(4))
    out["gamma_real_entries"] = [bool(nrm(g.imag) == 0) for g in GAMMA]
    out["B_gamma_B^-1_minus_conj_gamma"] = max(nrm(BCONJ @ g @ np.linalg.inv(BCONJ) - g.conj()) for g in GAMMA)
    out["B^T_C_B_minus_C"] = nrm(BCONJ.T @ C4 @ BCONJ - C4)
    out["det_B"] = complex(np.linalg.det(BCONJ)).real
    ph, la = pf_dense(C4)
    out["Pf_C4"] = (ph * math.exp(la)).real
    # tensor forms used in Lemma 1.1 of the note
    i2 = np.eye(2)
    out["tensor_forms"] = max(nrm(GAMMA[0] - np.kron(PAULI[2], i2)),
                              max(nrm(GAMMA[i + 1] + np.kron(PAULI[1], PAULI[i])) for i in range(3)),
                              nrm(C4 - np.kron(PAULI[0], EPS)), nrm(G5 + np.kron(PAULI[0], i2)),
                              nrm(BCONJ + np.kron(i2, EPS)), nrm(G5.T - C4 @ G5 @ ci))
    # generators of S_R: i gamma_rho gamma_5 (reflection of axis rho), i (gamma_rho - gamma_kappa) gamma_5 / sqrt 2
    gen = 0.0
    for rho in range(4):
        sm = 1j * GAMMA[rho] @ G5
        gen = max(gen, nrm(sm.T @ C4 @ sm - C4),
                  max(nrm(sm @ ((-1 if nu == rho else 1) * GAMMA[nu]) - GAMMA[nu] @ sm) for nu in range(4)))
        for kap in range(rho + 1, 4):
            sm = 1j * (GAMMA[rho] - GAMMA[kap]) @ G5 / math.sqrt(2)
            perm = list(range(4))
            perm[rho], perm[kap] = kap, rho
            gen = max(gen, nrm(sm.T @ C4 @ sm - C4), max(nrm(sm @ GAMMA[perm[nu]] - GAMMA[nu] @ sm) for nu in range(4)))
    out["S_R_generator_formulas"] = gen
    assert out["tensor_forms"] < 1e-15 and gen < 1e-14
    assert out["C_plus_C^T"] == 0 and max(out["C_gamma_C^-1_plus_gamma^T"]) < 1e-14
    assert min(out["C_gamma_C^-1_minus_gamma^T"]) > 1.0          # the sign is minus for every mu
    assert out["B_gamma_B^-1_minus_conj_gamma"] < 1e-14 and out["B^T_C_B_minus_C"] < 1e-14
    assert abs(out["Pf_C4"] + 1) < 1e-14
    return out


def pf_ratio(a, c):
    pa, la = pf_blocked(a)
    pc, lc = pf_blocked(c)
    return pa / pc, la - lc


def operator_checks(lat, t, q, m, b, cf, cc, pfc_f, pfc_c, pivoted_crosscheck=False):
    """All (Q4)-(Q5) checks at one (m, b). Returns (dict, D', D_W)."""
    out = {"m": m, "b": b}
    nf, nc = 12 * lat.V, 12 * lat.Vc
    big_l = lat.L
    b_l = big_l ** 3 * (big_l ** 2 - 1) / 8.0
    gap = min(b, 1.0 / (2.0 * b_l))
    d = dirac(t, m)
    qf = lift(q)
    lop = d + b * qf.T @ qf
    # Re D_W = m + (1/2) sum (T-1)^dagger (T-1)
    lap = sum((t[mu] - np.eye(3 * lat.V)).T @ (t[mu] - np.eye(3 * lat.V)) for mu in range(4))
    out["ReD_identity_residual"] = nrm(0.5 * (d + d.conj().T) - lift(m * np.eye(3 * lat.V) + 0.5 * lap))
    re_lop = m * np.eye(3 * lat.V) + 0.5 * lap + b * q.T @ q
    out["gamma_L_b"] = gap
    out["min_eig_Re_Lop"] = float(np.linalg.eigvalsh(re_lop)[0])
    out["m_plus_gamma"] = m + gap
    linv = np.linalg.inv(lop)
    assert np.all(np.isfinite(lop)) and np.all(np.isfinite(linv)) and np.all(np.isfinite(re_lop))
    out["norm_Lop_inverse"] = float(np.linalg.norm(linv, 2))
    out["bound_Lop_inverse"] = 1.0 / (m + gap)
    dp = b * np.eye(nc) - b * b * qf @ linv @ qf.T
    out["antisym_C_DW"] = nrm(cf @ d + (cf @ d).T)
    out["antisym_C_Lop"] = nrm(cf @ lop + (cf @ lop).T)
    out["antisym_C_Dprime"] = nrm(cc @ dp + (cc @ dp).T)
    bf, bc = np.kron(np.eye(3 * lat.V), BCONJ), np.kron(np.eye(3 * lat.Vc), BCONJ)
    out["conj_Lop_minus_B_Lop_B^-1"] = nrm(lop.conj() - bf @ lop @ np.linalg.inv(bf))
    out["conj_Dprime_minus_B_Dprime_B^-1"] = nrm(dp.conj() - bc @ dp @ np.linalg.inv(bc))
    # Pfaffians (explicit routine), normalized by Pf(C) of the same space
    ph_d, la_d = pf_blocked(cf @ d)
    ph_l, la_l = pf_blocked(cf @ lop)
    acd = cc @ dp
    ph_p, la_p = pf_dense(0.5 * (acd - acd.T))
    r_d, r_l, r_p = ph_d / pfc_f[0], ph_l / pfc_f[0], ph_p / pfc_c[0]
    l_d, l_l, l_p = la_d - pfc_f[1], la_l - pfc_f[1], la_p - pfc_c[1]
    out["Pf_C_Lop_over_Pf_C"] = {"phase_re": r_l.real, "phase_im": r_l.imag, "log_abs": l_l}
    out["Pf_C_DW_over_Pf_C"] = {"phase_re": r_d.real, "phase_im": r_d.imag, "log_abs": l_d}
    out["Pf_C_Dprime_over_Pf_C"] = {"phase_re": r_p.real, "phase_im": r_p.imag, "log_abs": l_p}
    if pivoted_crosscheck:
        ph_x, la_x = pf_dense(cf @ d)
        out["blocked_vs_pivoted_Pf_C_DW"] = abs(ph_x - ph_d) + abs(la_x - la_d)
        assert out["blocked_vs_pivoted_Pf_C_DW"] < 1e-8
    out["Pf_identity_phase_residual"] = abs(r_d - r_l * r_p)
    out["Pf_identity_log_residual"] = abs(l_d - (-6 * lat.Vc * math.log(b) + l_l + l_p))
    # unnormalized matrix form  b^{6 Vc} Pf(C_c) Pf(C_f D_W) = Pf(C_f Lop) Pf(C_c D')
    out["Pf_matrix_identity_phase_residual"] = abs(pfc_c[0] * ph_d - ph_l * ph_p)
    # determinants
    s_d, ld_d = slogdet(d)
    s_l, ld_l = slogdet(lop)
    s_p, ld_p = slogdet(dp)
    out["det_identity_log_residual"] = abs(ld_d + 12 * lat.Vc * math.log(b) - ld_l - ld_p)
    out["det_identity_sign_residual"] = abs(s_d - s_l * s_p)
    out["Pf^2_minus_det_Lop"] = {"phase": abs(r_l * r_l - s_l), "log": abs(2 * l_l - ld_l)}
    out["Pf^2_minus_det_DW"] = {"phase": abs(r_d * r_d - s_d), "log": abs(2 * l_d - ld_d)}
    out["det_DW_sign"] = s_d.real
    # inverse identity
    dinv = np.linalg.inv(d)
    out["cond_DW"] = float(np.linalg.cond(d))
    inv_rhs = np.eye(nc) / b + qf @ dinv @ qf.T
    out["inverse_identity_residual"] = nrm(dp @ inv_rhs - np.eye(nc))
    # assertions
    scale = max(1.0, out["cond_DW"] * 1e-6)
    assert out["ReD_identity_residual"] < TOL
    assert out["antisym_C_DW"] < TOL and out["antisym_C_Lop"] < TOL and out["antisym_C_Dprime"] < TOL * scale
    assert out["conj_Lop_minus_B_Lop_B^-1"] < TOL and out["conj_Dprime_minus_B_Dprime_B^-1"] < TOL * scale
    assert out["Pf_identity_phase_residual"] < 1e-6 and out["Pf_identity_log_residual"] < 1e-6 * scale
    assert out["Pf_matrix_identity_phase_residual"] < 1e-6
    assert out["det_identity_log_residual"] < 1e-6 * scale and out["det_identity_sign_residual"] < 1e-6
    assert out["Pf^2_minus_det_Lop"]["phase"] < 1e-6 and out["Pf^2_minus_det_Lop"]["log"] < 1e-6
    assert out["Pf^2_minus_det_DW"]["phase"] < 1e-6 and out["Pf^2_minus_det_DW"]["log"] < 1e-6 * scale
    assert abs(r_l.imag) < 1e-6 and abs(r_d.imag) < 1e-6 and abs(r_p.imag) < 1e-6
    assert out["inverse_identity_residual"] < TOL * out["cond_DW"]
    if m + gap > 0:
        assert out["min_eig_Re_Lop"] >= m + gap - TOL
        assert out["norm_Lop_inverse"] <= 1.0 / (m + gap) + TOL
        assert r_l.real > 0.999999                                   # Pf(C Lop)/Pf(C) > 0
    return out, dp, d


def colour_space_checks(lat, w, t, q):
    """(Q1) algebra, (Q2), (Q3) on the site x colour space (Q and T_mu act trivially on spin)."""
    out = {}
    big_l = lat.L
    b_l = big_l ** 3 * (big_l ** 2 - 1) / 8.0
    one = np.eye(3 * lat.V)
    out["T_orthogonal_residual"] = max(nrm(t[mu] @ t[mu].T - one) for mu in range(4))
    qqt = q @ q.T
    out["QQ^T_minus_1"] = nrm(qqt - np.eye(3 * lat.Vc))
    out["QQ^T_min_eig"] = float(np.linalg.eigvalsh(qqt)[0])
    out["norm_Q"] = float(np.linalg.norm(q, 2))
    lap = sum((t[mu] - one).T @ (t[mu] - one) for mu in range(4))
    form = q.T @ q + b_l * lap - one
    assert np.all(np.isfinite(form)) and np.all(np.isfinite(qqt))
    out["B_L"] = b_l
    out["poincare_min_eig"] = float(np.linalg.eigvalsh(form)[0])
    ev = np.linalg.eigvalsh(lap)
    out["min_eig_sum_(T-1)^T(T-1)"] = float(ev[0])
    if ev[0] > 1e-8:
        chol = np.linalg.cholesky(lap)
        ci = np.linalg.inv(chol)
        out["B_optimal_numeric"] = float(np.linalg.eigvalsh(ci @ (one - q.T @ q) @ ci.T)[-1])
    assert out["T_orthogonal_residual"] < 1e-12
    assert out["norm_Q"] <= 1 + 1e-12
    assert out["poincare_min_eig"] > -1e-9 * b_l
    return out


def gauge_checks(lat, rng, u, w, t, q, m):
    """Q[W^g] = g_c Q[W] g^T and D_W[W^g] = g D_W[W] g^T for g = (random sign) x Ad(h), h Haar."""
    out = {}
    hgt = haar_su2(rng, lat.V)
    sgn = rng.choice([-1.0, 1.0], size=lat.V)
    g_ad = adjoint(hgt)
    fwd = [lat.idx(lat.sites + lat.unit[mu]) for mu in range(4)]
    u_g = np.zeros_like(u)
    for mu in range(4):
        u_g[:, mu] = hgt @ u[:, mu] @ np.conj(np.swapaxes(hgt[fwd[mu]], -1, -2))
    w_g = np.zeros_like(w)
    for mu in range(4):
        w_g[:, mu] = (sgn[:, None, None] * g_ad) @ w[:, mu] @ np.swapaxes(sgn[fwd[mu], None, None] * g_ad[fwd[mu]], -1, -2)
    w_from_u = link_field(lat, u_g)
    for mu in range(4):
        w_from_u[:, mu] *= (sgn * sgn[fwd[mu]])[:, None, None]
    out["Ad_homomorphism_residual"] = nrm(w_from_u - w_g)
    gm = np.zeros((3 * lat.V, 3 * lat.V))
    for i in range(lat.V):
        gm[3 * i:3 * i + 3, 3 * i:3 * i + 3] = sgn[i] * g_ad[i]
    centres = lat.idx(lat.L * lat.csites)
    gc = np.zeros((3 * lat.Vc, 3 * lat.Vc))
    for i, j in enumerate(centres):
        gc[3 * i:3 * i + 3, 3 * i:3 * i + 3] = sgn[j] * g_ad[j]
    t_g = shifts(lat, w_g)
    q_g = block_average(lat, w_g)
    out["Q_gauge_covariance_residual"] = nrm(q_g - gc @ q @ gm.T)
    out["DW_gauge_covariance_residual"] = nrm(dirac(t_g, m) - lift(gm) @ dirac(t, m) @ lift(gm).T)
    assert out["Ad_homomorphism_residual"] < 1e-12
    assert out["Q_gauge_covariance_residual"] < 1e-12 and out["DW_gauge_covariance_residual"] < 1e-12
    return out


def symmetry_checks(lat, u, w, t, q, m, b, aff, label, dprime=None):
    """Pull-back covariance under gamma: x -> R x + L a."""
    out = {"label": label, "perm": list(aff.perm), "eps": list(aff.eps), "a": [int(k) for k in aff.a]}
    assert aff.compatible(lat)
    centres = lat.L * lat.csites
    out["centres_to_centres"] = bool(np.all(aff.act(lat, centres) == lat.L * aff.act_coarse(lat, lat.csites)))
    assert out["centres_to_centres"]
    w_p = aff.pull_links(lat, w, lambda z: np.swapaxes(z, -1, -2))
    t_p = shifts(lat, w_p)
    q_p = block_average(lat, w_p)
    pf = np.kron(aff.site_matrix(lat), np.eye(3))
    pc = np.kron(aff.coarse_matrix(lat), np.eye(3))
    s = aff.spin_matrix()
    out["S_intertwiner_residual"] = max(nrm(s @ (aff.eps[nu] * GAMMA[aff.perm[nu]]) - GAMMA[nu] @ s) for nu in range(4))
    out["S^T_C_S_minus_C"] = nrm(s.T @ C4 @ s - C4)
    out["S_unitary_residual"] = nrm(s @ s.conj().T - I4)
    # O(3) link-field form (the seam is transported with the links)
    out["Q_covariance_O3_residual"] = nrm(q_p @ pf - pc @ q)
    d = dirac(t, m)
    d_p = dirac(t_p, m)
    big = np.kron(pf, s)
    out["DW_covariance_O3_residual"] = nrm(d_p @ big - big @ d)
    assert out["S_intertwiner_residual"] < 1e-12 and out["S^T_C_S_minus_C"] < 1e-12
    assert out["Q_covariance_O3_residual"] < 1e-12 and out["DW_covariance_O3_residual"] < 1e-12
    time_axis_fixed = lat.seam is None or aff.perm[lat.seam[0]] == lat.seam[0]
    out["time_axis_preserved"] = bool(time_axis_fixed)
    if time_axis_fixed:
        # fixed seam: pull back U only, compensate the moved seam by the sign sigma
        u_p = aff.pull_links(lat, u, lambda z: np.conj(np.swapaxes(z, -1, -2)))
        s_old = lat.seam_signs()
        s_new = aff.pull_links(lat, s_old[:, :, None, None], lambda z: z)[:, :, 0, 0]
        sigma = seam_gauge(lat, s_old, s_new)
        out["sigma_minus_sites"] = int(np.sum(sigma < 0))
        if lat.seam is not None:
            # closed formulas of (Q1.d): tau' and z_phi = -1 on the layers tau'+1, ..., tau
            axis, tau = lat.seam
            n0, r0 = int(lat.N[axis]), aff.eps[axis]
            tau_p = (r0 * (tau - lat.L * int(aff.a[axis])) - (1 - r0) // 2) % n0
            layers, tt = set(), (tau_p + 1) % n0
            if tau_p != tau % n0:
                while True:
                    layers.add(tt)
                    if tt == tau % n0:
                        break
                    tt = (tt + 1) % n0
            z = np.array([-1.0 if x[axis] in layers else 1.0 for x in lat.sites])
            out["tau_prime"] = int(tau_p)
            out["seam_of_pulled_signs_at_tau_prime"] = bool(
                np.all((s_new[:, axis] == -1) == (lat.sites[:, axis] == tau_p))
                and np.all(np.delete(s_new, axis, axis=1) == 1))
            out["z_phi_formula_matches"] = bool(np.all(z == sigma) or np.all(z == -sigma))
            assert out["seam_of_pulled_signs_at_tau_prime"] and out["z_phi_formula_matches"]
        w_u = link_field(lat, u_p)
        t_u = shifts(lat, w_u)
        q_u = block_average(lat, w_u)
        sf = np.kron(np.diag(sigma), np.eye(3))
        sc = np.kron(np.diag(sigma[lat.idx(centres)]), np.eye(3))
        ghat = np.kron(sf @ pf, s)
        ghat_c = np.kron(sc @ pc, s)
        out["Q_covariance_fixed_seam_residual"] = nrm(lift(q_u) @ ghat - ghat_c @ lift(q))
        d_u = dirac(t_u, m)
        out["DW_covariance_fixed_seam_residual"] = nrm(d_u @ ghat - ghat @ d)
        cf = np.kron(np.eye(3 * lat.V), C4)
        cc = np.kron(np.eye(3 * lat.Vc), C4)
        out["ghat^T_C_ghat_minus_C"] = max(nrm(ghat.T @ cf @ ghat - cf), nrm(ghat_c.T @ cc @ ghat_c - cc))
        assert out["Q_covariance_fixed_seam_residual"] < 1e-12 and out["DW_covariance_fixed_seam_residual"] < 1e-12
        assert out["ghat^T_C_ghat_minus_C"] < 1e-12
        if dprime is not None:
            qf = lift(q_u)
            dp_u = b * np.eye(12 * lat.Vc) - b * b * qf @ np.linalg.solve(d_u + b * qf.T @ qf, qf.T)
            out["Dprime_covariance_fixed_seam_residual"] = nrm(dp_u @ ghat_c - ghat_c @ dprime)
            assert out["Dprime_covariance_fixed_seam_residual"] < 1e-9
    return out


def run_case(name, shape, block, seam, kind, params, affines, rng, bruteforce=True, pivoted_crosscheck=False):
    t0 = time.time()
    lat = Lattice(shape, block, seam)
    u = gauge_field(lat, rng, kind)
    w = link_field(lat, u)
    t = shifts(lat, w)
    q = block_average(lat, w)
    out = {"name": name, "fine_shape": [int(k) for k in lat.N], "L": block, "coarse_shape": [int(k) for k in lat.n],
           "seam": None if seam is None else {"axis": seam[0], "tau": seam[1]}, "field": kind,
           "dim_fine": 12 * lat.V, "dim_coarse": 12 * lat.Vc}
    # seam inside a block?  (a box link of some block carries the sign)
    if seam is not None:
        axis, tau = seam
        inside = any(((lat.L * xc[axis] + r) % lat.N[axis]) == tau % lat.N[axis]
                     for xc in lat.csites for r in range(-lat.h, lat.h))
        out["seam_crosses_a_block"] = bool(inside)
    if bruteforce:
        res, count = 0.0, 0
        for xi in range(min(lat.Vc, 2)):
            for r in itertools.product(range(-lat.h, lat.h + 1), repeat=4):
                bf, npaths = transport_bruteforce(lat, w, lat.csites[xi], np.array(r))
                j = int(lat.idx(lat.L * lat.csites[xi] + np.array(r)))
                res = max(res, nrm(bf / lat.L ** 2 - q[3 * xi:3 * xi + 3, 3 * j:3 * j + 3]))
                count += npaths
        out["Q_vs_bruteforce_paths_residual"] = res
        out["bruteforce_paths_enumerated"] = count
        assert res < 1e-13
    out["Q_real"] = bool(np.isrealobj(q))
    qf = lift(q)
    out["Q_gamma_commutator"] = max(nrm(qf @ np.kron(np.eye(3 * lat.V), g) - np.kron(np.eye(3 * lat.Vc), g) @ qf)
                                    for g in GAMMA)
    cf = np.kron(np.eye(3 * lat.V), C4)
    cc = np.kron(np.eye(3 * lat.Vc), C4)
    out["Q_C_commutator"] = nrm(qf @ cf - cc @ qf)
    assert out["Q_gamma_commutator"] == 0 and out["Q_C_commutator"] == 0
    out["colour_space"] = colour_space_checks(lat, w, t, q)
    if kind == "identity":
        assert out["colour_space"]["QQ^T_minus_1"] < 1e-13
    if params:
        out["gauge"] = gauge_checks(lat, rng, u, w, t, q, params[0][0])
        pfc_f, pfc_c = pf_blocked(cf), pf_dense(cc)
        out["Pf_C_fine"] = {"phase_re": pfc_f[0].real, "log_abs": pfc_f[1], "expected": (-1.0) ** (3 * lat.V)}
        assert abs(pfc_f[0] - (-1.0) ** (3 * lat.V)) < 1e-9 and abs(pfc_f[1]) < 1e-9
        out["operators"] = []
        first_dp = None
        for m, b in params:
            res, dp, _ = operator_checks(lat, t, q, m, b, cf, cc, pfc_f, pfc_c,
                                         pivoted_crosscheck and first_dp is None)
            out["operators"].append(res)
            if first_dp is None:
                first_dp = dp
        out["symmetry"] = [symmetry_checks(lat, u, w, t, q, params[0][0], params[0][1], aff, label, first_dp)
                           for label, aff in affines]
    out["seconds"] = round(time.time() - t0, 2)
    return out


def sign_scan():
    """Small lattice, Haar links, masses outside the gap window, chosen between consecutive real
    eigenvalue pairs of D_W(0): the identity with its sign, on backgrounds where Pf(C D_W)/Pf(C) < 0.
    All Pfaffians here use the fully pivoted routine."""
    rng = np.random.default_rng(SEED + 1)
    lat = Lattice((3, 3, 3, 3), 3, (0, 2))
    cf = np.kron(np.eye(3 * lat.V), C4)
    cc = np.kron(np.eye(3 * lat.Vc), C4)
    pfc_f, pfc_c = pf_dense(cf), pf_dense(cc)
    rows = []
    for sample in range(2):
        u = gauge_field(lat, rng, "haar")
        w = link_field(lat, u)
        t = shifts(lat, w)
        q = block_average(lat, w)
        qf = lift(q)
        ev = np.linalg.eigvals(dirac(t, 0.0))
        real = np.sort(ev[np.abs(ev.imag) < 1e-7].real)
        assert len(real) >= 4 and len(real) % 2 == 0 and np.max(np.abs(real[0::2] - real[1::2])) < 1e-7
        pairs = real[0::2]
        upper = pairs[1] + 0.1 if len(pairs) == 2 else min(pairs[1] + 0.1, 0.5 * (pairs[1] + pairs[2]))
        assert pairs[1] - pairs[0] > 1e-3 and upper - pairs[1] > 1e-3
        masses = [-(pairs[0] - 0.1), -0.5 * (pairs[0] + pairs[1]), -upper]
        for m in masses:
            b = 1.0
            d = dirac(t, m)
            lop = d + b * qf.T @ qf
            dp = b * np.eye(12 * lat.Vc) - b * b * qf @ np.linalg.solve(lop, qf.T)
            ph_d, la_d = pf_dense(cf @ d)
            ph_l, la_l = pf_dense(cf @ lop)
            acd = cc @ dp
            ph_p, la_p = pf_dense(0.5 * (acd - acd.T))
            s_d, ld_d = slogdet(d)
            r_d, r_l, r_p = ph_d / pfc_f[0], ph_l / pfc_f[0], ph_p / pfc_c[0]
            below = int(np.sum(pairs < -m))
            row = {"sample": sample, "m": float(m), "b": b,
                   "real_eigenvalue_pairs_of_DW(0)_below_minus_m": below,
                   "sign_Pf_C_DW_over_Pf_C": r_d.real, "sign_Pf_C_Lop_over_Pf_C": r_l.real,
                   "sign_Pf_C_Dprime_over_Pf_C": r_p.real,
                   "phase_residual": abs(r_d - r_l * r_p),
                   "log_residual": abs((la_d - pfc_f[1]) - (la_l - pfc_f[1]) - (la_p - pfc_c[1]) + 6 * lat.Vc * math.log(b)),
                   "Pf^2_minus_det_DW": abs(r_d ** 2 - s_d) + abs(2 * (la_d - pfc_f[1]) - ld_d),
                   "min_singular_value_Lop": float(np.linalg.svd(lop, compute_uv=False)[-1])}
            assert row["phase_residual"] < 1e-6 and row["log_residual"] < 1e-6
            assert row["Pf^2_minus_det_DW"] < 1e-6
            assert abs(r_d.real - (-1.0) ** below) < 1e-6 and abs(r_d.imag) < 1e-6
            rows.append(row)
    negative = sum(1 for r in rows if r["sign_Pf_C_DW_over_Pf_C"] < 0)
    assert negative > 0
    return {"lattice": [3, 3, 3, 3], "L": 3, "rows": rows, "rows_with_negative_Pf_C_DW": negative}


def dirichlet(block, theta):
    s = math.sin(theta / 2)
    return 1.0 if abs(s) < 1e-14 else math.sin(block * theta / 2) / (block * s)


def q6_checks():
    out = {}
    # (a) periodic in all directions, U = 1: constants
    lat = Lattice((6, 3, 3, 3), 3, None)
    u = gauge_field(lat, None, "identity")
    w = link_field(lat, u)
    t = shifts(lat, w)
    q = block_average(lat, w)
    qf = lift(q)
    const_c = np.kron(np.ones((lat.Vc, 1)), np.eye(12))
    const_f = np.kron(np.ones((lat.V, 1)), np.eye(12))
    rows = []

    def dprime(m, b):
        lop = dirac(t, m) + b * qf.T @ qf
        return b * np.eye(12 * lat.Vc) - b * b * qf @ np.linalg.solve(lop, qf.T)

    for m, b in ((0.05, 1.0), (-0.01, 1.0), (0.3, 0.5), (0.0, 1.0), (-0.005, 0.01)):
        dp = dprime(m, b)
        target = b * m / (b + m)
        row = {"m": m, "b": b, "b_m_over_b_plus_m": target,
               "residual_Dprime_on_constants": nrm(dp @ const_c - target * const_c),
               "residual_DW_on_constants": nrm(dirac(t, m) @ const_f - m * const_f),
               "rescaled_mass_L_b_m_over_b_plus_m": lat.L * target}
        assert row["residual_Dprime_on_constants"] < 1e-10 and row["residual_DW_on_constants"] < 1e-12
        rows.append(row)
    out["periodic_constants"] = {"fine_shape": [6, 3, 3, 3], "L": 3, "rows": rows,
                                 "Q_const_minus_L^2_const": nrm(qf @ const_f - lat.L ** 2 * const_c),
                                 "Q^T_const_minus_L^-2_const": nrm(qf.T @ const_c - const_f / lat.L ** 2)}
    assert out["periodic_constants"]["Q_const_minus_L^2_const"] < 1e-12
    delta, b = 1e-4, 1.0
    num = [lat.L * float((const_c[:, 0] @ dprime(s * delta, b) @ const_c[:, 0]).real) / lat.Vc for s in (1, -1)]
    out["mass_map_derivative_at_0"] = {"b": b, "delta": delta, "central_difference": (num[0] - num[1]) / (2 * delta),
                                       "expected": float(lat.L)}
    assert abs(out["mass_map_derivative_at_0"]["central_difference"] - lat.L) < 1e-6
    # (b) antiperiodic time, U = 1: spatially constant coarse modes exp(i P_0 X_0), P_0 in (pi/n_0)(2Z+1)
    lat = Lattice((9, 3, 3, 3), 3, (0, 8))
    u = gauge_field(lat, None, "identity")
    w = link_field(lat, u)
    t = shifts(lat, w)
    q = block_average(lat, w)
    qf = lift(q)
    rows = []
    for m, b in ((0.05, 1.0), (-0.01, 1.0), (0.0, 1.0)):
        dp = b * np.eye(12 * lat.Vc) - b * b * qf @ np.linalg.solve(dirac(t, m) + b * qf.T @ qf, qf.T)
        for k in range(lat.n[0]):
            p0 = math.pi * (2 * k + 1) / lat.n[0]
            minv = np.eye(4, dtype=complex) / b
            for l0 in range(lat.L):
                p = (p0 + 2 * math.pi * l0) / lat.L
                dhat = (m + 1 - math.cos(p)) * I4 + 1j * math.sin(p) * GAMMA[0]
                minv += dirichlet(lat.L, p) ** 2 * np.linalg.inv(dhat)
            mk = np.linalg.inv(minv)
            wave = np.exp(1j * p0 * lat.csites[:, 0])
            chi = np.kron(wave[:, None], np.eye(12))
            target = np.kron(wave[:, None], np.kron(np.eye(3), mk))
            row = {"m": m, "b": b, "P_0_over_pi": (2 * k + 1) / lat.n[0],
                   "residual_Dprime_mode_formula": nrm(dp @ chi - target),
                   "mode_matrix_eigenvalues": [[float(e.real), float(e.imag)] for e in np.linalg.eigvals(mk)],
                   "b_m_over_b_plus_m": b * m / (b + m)}
            assert row["residual_Dprime_mode_formula"] < 1e-10
            rows.append(row)
    out["antiperiodic_modes"] = {"fine_shape": [9, 3, 3, 3], "L": 3, "seam_tau": 8, "rows": rows}
    # formula only: lowest mode P_0 = pi/n_0 as n_0 grows (limit b m/(b+m))
    table = []
    for n0 in (2, 8, 32, 128, 512):
        m, b, block = 0.05, 1.0, 3
        p0 = math.pi / n0
        minv = np.eye(4, dtype=complex) / b
        for l0 in range(block):
            p = (p0 + 2 * math.pi * l0) / block
            minv += dirichlet(block, p) ** 2 * np.linalg.inv((m + 1 - math.cos(p)) * I4 + 1j * math.sin(p) * GAMMA[0])
        mk = np.linalg.inv(minv)
        table.append({"n_0": n0, "norm_modeMatrix_minus_bm/(b+m)": float(np.linalg.norm(mk - b * m / (b + m) * I4, 2))})
    out["antiperiodic_lowest_mode_formula_vs_n0"] = {"m": 0.05, "b": 1.0, "L": 3, "rows": table}
    return out


def main():
    t_start = time.time()
    rng = np.random.default_rng(SEED)
    result = {"seed": SEED, "numpy": np.__version__, "spin": spin_checks()}
    # exact path-counting constant
    result["kappa"] = {}
    for block in (3, 5, 7):
        kmax, central, closed = kappa_table(block)
        assert kmax == central == closed
        result["kappa"][str(block)] = {"max_link_kappa": str(kmax), "central_link_kappa": str(central),
                                       "L^3(L^2-1)/8": str(closed)}
    # Pfaffian routine self-test
    a = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    a = a - a.T
    ph, la = pf_dense(a)
    ph2, la2 = pf_blocked(a, bs=2)
    det = np.linalg.det(a)
    m6 = a[:4, :4]
    direct = m6[0, 1] * m6[2, 3] - m6[0, 2] * m6[1, 3] + m6[0, 3] * m6[1, 2]
    p4, l4 = pf_dense(m6)
    result["pfaffian_selftest"] = {"Pf^2_minus_det_8x8": abs((ph * math.exp(la)) ** 2 - det) / abs(det),
                                   "blocked_minus_dense_8x8": abs(ph * math.exp(la) - ph2 * math.exp(la2)),
                                   "dense_minus_formula_4x4": abs(p4 * math.exp(l4) - direct)}
    assert max(result["pfaffian_selftest"].values()) < 1e-10

    id4 = (0, 1, 2, 3)
    aff_thermal = [
        ("origin-fixing: time reflection, spatial 3-cycle, reflection of axis 2",
         Affine((0, 2, 3, 1), (-1, 1, -1, 1), (0, 0, 0, 0))),
        ("time translation by L", Affine(id4, (1, 1, 1, 1), (1, 0, 0, 0))),
        ("time reflection composed with time translation by L", Affine(id4, (-1, 1, 1, 1), (1, 0, 0, 0))),
    ]
    aff_g3 = [
        ("origin-fixing: time reflection, swap of axes 1,2, reflection of axis 3",
         Affine((0, 2, 1, 3), (-1, 1, 1, -1), (0, 0, 0, 0))),
        ("translation by L along axis 3", Affine(id4, (1, 1, 1, 1), (0, 0, 0, 1))),
        ("swap of time axis 0 and spatial axis 1 with a reflection (seam moves to axis 1)",
         Affine((1, 0, 2, 3), (1, -1, 1, 1), (0, 0, 0, 0))),
    ]
    params = [(0.05, 1.0), (-0.01, 1.0)]
    cases = []
    for kind in ("near_identity", "haar"):
        cases.append(run_case("G1 seam inside a block", (6, 3, 3, 3), 3, (0, 5), kind,
                              params + [(-0.005, 0.01)], aff_thermal, rng, pivoted_crosscheck=(kind == "haar")))
        cases.append(run_case("G2 seam on a block boundary", (6, 3, 3, 3), 3, (0, 1), kind, params, aff_thermal, rng))
        cases.append(run_case("G3 one coarse time slice, seam inside the block", (3, 3, 3, 6), 3, (0, 2), kind,
                              params, aff_g3, rng))
    cases.append(run_case("G1 at U = 1, seam inside a block", (6, 3, 3, 3), 3, (0, 5), "identity",
                          [(0.05, 1.0)], aff_thermal, rng))
    cases.append(run_case("P1 periodic in all directions, U = 1", (6, 3, 3, 3), 3, None, "identity",
                          [(0.05, 1.0), (-0.005, 0.01)], aff_thermal, rng))
    result["cases"] = cases
    # L = 5: colour-space statements only
    l5 = []
    for kind in ("identity", "near_identity", "haar"):
        l5.append(run_case("L = 5, colour space only", (5, 5, 5, 5), 5, (0, 4), kind, [], [], rng, bruteforce=False))
    lat5 = Lattice((5, 5, 5, 5), 5, (0, 4))
    w5 = link_field(lat5, gauge_field(lat5, rng, "haar"))
    q5 = block_average(lat5, w5)
    res5 = 0.0
    for r in ((2, -2, 1, 0), (-2, 2, 2, -1), (1, 1, -2, 2), (2, 2, 2, 2)):
        bf, _ = transport_bruteforce(lat5, w5, lat5.csites[0], np.array(r))
        j = int(lat5.idx(np.array(r)))
        res5 = max(res5, nrm(bf / 25.0 - q5[0:3, 3 * j:3 * j + 3]))
    assert res5 < 1e-13
    result["L5_cases"] = l5
    result["L5_Q_vs_bruteforce_paths_residual"] = res5
    result["sign_scan"] = sign_scan()
    result["q6"] = q6_checks()
    result["seconds_total"] = round(time.time() - t_start, 1)
    Path(__file__).with_name("majorana_block_verification.json").write_text(json.dumps(result, indent=1) + "\n")

    print("C gamma_mu C^-1 = -gamma_mu^T for all mu; Pf(C4) =", result["spin"]["Pf_C4"])
    for block, row in result["kappa"].items():
        print(f"L={block}: max kappa = {row['max_link_kappa']} = L^3(L^2-1)/8")
    for c in cases + l5:
        cs = c["colour_space"]
        print(f"{c['name']:<48s} {c['field']:<13s} |Q|={cs['norm_Q']:.6f}  |QQ^T-1|={cs['QQ^T_minus_1']:.3e}  "
              f"Poincare min eig={cs['poincare_min_eig']:.4e}  B_opt={cs.get('B_optimal_numeric', float('nan')):.4f}"
              f"  [{c['seconds']} s]")
        for o in c.get("operators", []):
            pl, pd, pp = o["Pf_C_Lop_over_Pf_C"], o["Pf_C_DW_over_Pf_C"], o["Pf_C_Dprime_over_Pf_C"]
            print(f"    m={o['m']:+.3f} b={o['b']:.2f}  min eig Re Lop={o['min_eig_Re_Lop']:.5f} >= {o['m_plus_gamma']:.5f}"
                  f"  |Lop^-1|={o['norm_Lop_inverse']:.4f} <= {o['bound_Lop_inverse']:.3f}"
                  f"  sign Pf: Lop {pl['phase_re']:+.0f}, D_W {pd['phase_re']:+.0f}, D' {pp['phase_re']:+.0f}"
                  f"  Pf-id {o['Pf_identity_log_residual']:.1e}  inv-id {o['inverse_identity_residual']:.1e}")
    print("sign scan: rows with Pf(C D_W)/Pf(C) < 0:", result["sign_scan"]["rows_with_negative_Pf_C_DW"],
          "of", len(result["sign_scan"]["rows"]))
    print("Q6 periodic residuals:", [r["residual_Dprime_on_constants"] for r in result["q6"]["periodic_constants"]["rows"]])
    print("Q6 derivative:", result["q6"]["mass_map_derivative_at_0"]["central_difference"])
    print("total seconds:", result["seconds_total"])
    print("wrote majorana_block_verification.json")


if __name__ == "__main__":
    main()
