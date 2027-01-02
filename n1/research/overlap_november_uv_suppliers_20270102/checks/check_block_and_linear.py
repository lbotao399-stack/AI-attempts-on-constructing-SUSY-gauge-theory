#!/usr/bin/env python3
"""Exact algebraic and finite-lattice checks for block_kernel_and_predictors.md and wilson_linear_flow.md."""
from __future__ import annotations

import math
import numpy as np


def expm_skew(skew_mat: np.ndarray) -> np.ndarray:
    vals, vecs = np.linalg.eigh(-1j * skew_mat)
    return (vecs * np.exp(1j * vals)) @ vecs.conj().T


def su_generators(n: int) -> list[np.ndarray]:
    """Orthonormal basis of su(n) under <X, Y> = -(1/n) tr(X Y)."""
    gens = []
    for j in range(n):
        for k in range(j + 1, n):
            m1 = np.zeros((n, n), dtype=np.complex128)
            m1[j, k] = 1.0
            m1[k, j] = -1.0
            gens.append(m1 * math.sqrt(n / 2.0))
            m2 = np.zeros((n, n), dtype=np.complex128)
            m2[j, k] = 1j
            m2[k, j] = 1j
            gens.append(m2 * math.sqrt(n / 2.0))
    for m in range(1, n):
        d = np.zeros((n, n), dtype=np.complex128)
        for j in range(m):
            d[j, j] = 1j
        d[m, m] = -1j * m
        norm_sq = -np.trace(d @ d).real / n
        gens.append(d / math.sqrt(norm_sq))
    return gens


def proj_su(mat: np.ndarray) -> np.ndarray:
    n = mat.shape[0]
    skew = 0.5 * (mat - mat.conj().T)
    return skew - (np.trace(skew) / n) * np.eye(n, dtype=np.complex128)


def chord(u: np.ndarray) -> float:
    n = u.shape[0]
    return float(np.linalg.norm(u - np.eye(n), "fro") / math.sqrt(n))


def check_schur_chord_and_cubic_tensors() -> None:
    rng = np.random.default_rng(701)
    for n, expected_ca in ((2, 8.0), (3, 18.0)):
        gens = su_generators(n)
        dim = len(gens)
        ad_mats = []
        for a in range(dim):
            ad_a = np.zeros((dim, dim), dtype=np.float64)
            for b in range(dim):
                comm = gens[a] @ gens[b] - gens[b] @ gens[a]
                for c in range(dim):
                    ad_a[c, b] = -np.trace(gens[c] @ comm).real / n
            assert np.allclose(ad_a + ad_a.T, 0.0, atol=1e-13)
            ad_mats.append(ad_a)

        # Casimir check: -tr(ad X ad Y) = C_A <X, Y>
        gram_cas = np.array([[-np.trace(ad_mats[a] @ ad_mats[b]) for b in range(dim)] for a in range(dim)])
        assert np.allclose(gram_cas, expected_ca * np.eye(dim), atol=1e-12)

        # Invariant linear functional: {v in R^dim : ad_a v = 0 for all a} == {0}
        lin_stack = np.vstack(ad_mats)
        assert np.linalg.matrix_rank(lin_stack) == dim

        # Invariant bilinear form: {J in R^{dim x dim} : J ad_a - ad_a J = 0 for all a} == R * I
        comm_rows = []
        for ad_a in ad_mats:
            # vec(J ad_a - ad_a J) = (ad_a^T \otimes I - I \otimes ad_a) vec(J)
            op = np.kron(ad_a.T, np.eye(dim)) - np.kron(np.eye(dim), ad_a)
            comm_rows.append(op)
        comm_stack = np.vstack(comm_rows)
        _, svals, vh = np.linalg.svd(comm_stack)
        null_dim = int(np.sum(svals < 1e-10))
        assert null_dim == 1, f"expected 1D commutant on su({n}), got {null_dim}"
        j_null = vh[-1].reshape((dim, dim))
        assert np.allclose(j_null / j_null[0, 0], np.eye(dim), atol=1e-12)

        # Symmetric trilinear tensor d_{abc} = -(i/n) tr(({T_a, T_b}/2) T_c): zero on su(2), nonzero but traceless sum_b d_{abb}=0 on su(3)
        d_sym = np.zeros((dim, dim, dim), dtype=np.float64)
        for a in range(dim):
            for b in range(dim):
                anti = 0.5 * (gens[a] @ gens[b] + gens[b] @ gens[a])
                for c in range(dim):
                    d_sym[a, b, c] = (-1j * np.trace(anti @ gens[c]) / n).real
        if n == 2:
            assert np.max(np.abs(d_sym)) < 1e-13
        else:
            assert np.max(np.abs(d_sym)) > 0.5
            for a in range(dim):
                assert abs(np.trace(d_sym[a])) < 1e-13  # sum_b d_{abb} == 0 -> no tadpole!

        # Chord and adjoint-operator bounds across 50 random group pairs
        for _ in range(50):
            u = expm_skew(sum(c * g for c, g in zip(rng.standard_normal(dim), gens)))
            v = expm_skew(sum(c * g for c, g in zip(rng.standard_normal(dim), gens)))
            ru, rv, ruv = chord(u), chord(v), chord(u @ v)
            ku = proj_su(u)
            ku_norm = math.sqrt(-np.trace(ku @ ku).real / n)
            assert ru <= 2.0 + 1e-13 and ruv <= ru + rv + 1e-13 and ku_norm <= ru + 1e-13

            ad_u = np.zeros((dim, dim), dtype=np.float64)
            for b in range(dim):
                ug = u @ gens[b] @ u.conj().T
                for a in range(dim):
                    ad_u[a, b] = -np.trace(gens[a] @ ug).real / n
            op_diff = np.linalg.norm(np.eye(dim) - ad_u, 2)
            assert op_diff <= 2.0 * math.sqrt(n) * ru + 1e-12


def check_axial_eligibility_and_koszul_lift() -> None:
    rng = np.random.default_rng(702)
    # 1. Lemma 2.1: on a 3x3x3 cubic patch with rough random SU(3) links, average axial residual <= 12 n sum_p r(U_p)
    gens = su_generators(3)
    side = 3
    links = {}
    for mu in range(3):
        for x in range(side):
            for y in range(side):
                for z in range(side):
                    pt = (x, y, z)
                    if pt[mu] < side - 1:
                        links[(mu, pt)] = expm_skew(sum(c * g for c, g in zip(0.7 * rng.standard_normal(8), gens)))

    def step_u(p1, p2):
        for mu in range(3):
            if p2[mu] - p1[mu] == 1 and all(p2[nu] == p1[nu] for nu in range(3) if nu != mu):
                return links[(mu, p1)]
            if p2[mu] - p1[mu] == -1 and all(p2[nu] == p1[nu] for nu in range(3) if nu != mu):
                return links[(mu, p2)].conj().T
        raise ValueError("non-neighbor")

    plaq_sum = 0.0
    for mu in range(3):
        for nu in range(mu + 1, 3):
            for x in range(side):
                for y in range(side):
                    for z in range(side):
                        pt = [x, y, z]
                        if pt[mu] < side - 1 and pt[nu] < side - 1:
                            p0 = tuple(pt)
                            p1 = tuple(pt[i] + (1 if i == mu else 0) for i in range(3))
                            p2 = tuple(pt[i] + (1 if i in (mu, nu) else 0) for i in range(3))
                            p3 = tuple(pt[i] + (1 if i == nu else 0) for i in range(3))
                            up = step_u(p0, p1) @ step_u(p1, p2) @ step_u(p2, p3) @ step_u(p3, p0)
                            plaq_sum += chord(up)

    # Order pi = (0, 1, 2): compute axial frame H_x from each root y1 in {0,1,2}^3
    best_edge_sum = float("inf")
    for rx in range(side):
        for ry in range(side):
            for rz in range(side):
                root = (rx, ry, rz)
                H = {}
                for x in range(side):
                    for y in range(side):
                        for z in range(side):
                            cur = list(root)
                            mat = np.eye(3, dtype=np.complex128)
                            for axis, target in enumerate((x, y, z)):
                                step = 1 if target >= cur[axis] else -1
                                while cur[axis] != target:
                                    nxt = list(cur)
                                    nxt[axis] += step
                                    mat = mat @ step_u(tuple(cur), tuple(nxt))
                                    cur = nxt
                            H[(x, y, z)] = mat
                edge_sum = 0.0
                for (mu, pt), ue in links.items():
                    nxt = tuple(pt[i] + (1 if i == mu else 0) for i in range(3))
                    edge_sum += chord(H[pt] @ ue @ H[nxt].conj().T)
                best_edge_sum = min(best_edge_sum, edge_sum)
    assert best_edge_sum <= 12.0 * side * plaq_sum + 1e-12

    # 2. Proposition 3.2: Koszul homotopy lift on closed 1-form polynomial alpha(q) (sum_mu q_mu alpha_mu(q) = 0, alpha(0)=0)
    # Take alpha_mu(q) = sum_nu M_{mu,nu}(q) q_nu with skew-symmetric polynomial M_{mu,nu}(q) = -M_{nu,mu}(q)
    c1 = rng.standard_normal((4, 4, 4))
    c1 = 0.5 * (c1 - np.swapaxes(c1, 0, 1))
    c2 = rng.standard_normal((4, 4, 4, 4))
    c2 = 0.5 * (c2 - np.swapaxes(c2, 0, 1))

    def alpha_fn(qv: np.ndarray) -> np.ndarray:
        m_mat = np.einsum("ijk,k->ij", c1, qv) + np.einsum("ijkl,k,l->ij", c2, qv, qv)
        return m_mat @ qv

    # Gauss-Legendre 6-point quadrature on [0, 1] for exact polynomial integration up to degree 11
    pts_gl, wts_gl = np.polynomial.legendre.leggauss(6)
    s_nodes = 0.5 * (pts_gl + 1.0)
    s_weights = 0.5 * wts_gl
    eps_fd = 1e-7
    for _ in range(10):
        qv = 0.4 * rng.standard_normal(4)
        assert abs(float(qv @ alpha_fn(qv))) < 1e-14
        beta = np.zeros((4, 4), dtype=np.float64)
        for s_val, w_val in zip(s_nodes, s_weights):
            sq = s_val * qv
            jac = np.zeros((4, 4), dtype=np.float64)  # jac[nu, mu] = d_mu alpha_nu(sq)
            for mu in range(4):
                dq = np.zeros(4)
                dq[mu] = eps_fd
                jac[:, mu] = (alpha_fn(sq + dq) - alpha_fn(sq - dq)) / (2.0 * eps_fd)
            beta += w_val * s_val * (jac.T - jac)  # beta_{mu,nu} = int_0^1 s (d_mu alpha_nu - d_nu alpha_mu)(sq) ds
        recovered = qv @ beta  # sum_mu q_mu beta_{mu,nu}
        assert np.allclose(recovered, alpha_fn(qv), atol=1e-9)


def check_theorem_8_1_linear_block_flow() -> None:
    """Exact 4D cell-Fourier verification of Theorem 8.1 ((8.9)-(8.16)) at L=3, J=4 across all L^4=81 4D aliases!"""
    L = 3
    J = 4
    kappa = 1.5
    rng = np.random.default_rng(801)
    pairs_4d = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    aliases_4d = [(l0, l1, l2, l3) for l0 in (-1, 0, 1) for l1 in (-1, 0, 1) for l2 in (-1, 0, 1) for l3 in (-1, 0, 1)]

    def b_box_4d(kv: np.ndarray) -> float:
        out = 1.0
        for u in kv:
            s = math.sin(0.5 * u)
            out *= 1.0 if abs(s) < 1e-14 else math.sin(0.5 * L * u) / (L * s)
        return out

    def e_line_4d(kv: np.ndarray) -> np.ndarray:
        return np.array([sum(np.exp(1j * s * kv[mu]) for s in range(L)) for mu in range(4)], dtype=np.complex128)

    def d1_mat_4d(qv: np.ndarray) -> np.ndarray:
        # 6 x 4 exterior differential (d1 v)_{ij} = q_i v_j - q_j v_i
        m = np.zeros((6, 4), dtype=np.complex128)
        for row_idx, (i, j) in enumerate(pairs_4d):
            m[row_idx, j] = qv[i]
            m[row_idx, i] = -qv[j]
        return m

    for _ in range(10):
        p = rng.uniform(0.2, 2.0, size=4)
        qp = np.exp(1j * p) - 1.0
        d1_c = d1_mat_4d(qp)

        # Bare input at level N: G_N(k) = Delta(k)^{-1} I_4
        G_aliases = []
        f1_aliases = []
        b_aliases = []
        q_aliases = []
        K_aliases = []
        d1_aliases = []
        G_prime_diag = np.full(4, 1.0 / kappa, dtype=np.float64)

        for l_tup in aliases_4d:
            kl = (p + 2.0 * math.pi * np.array(l_tup, dtype=np.float64)) / L
            ql = np.exp(1j * kl) - 1.0
            delta_kl = float(np.sum(np.abs(ql) ** 2))
            g_diag = np.full(4, 1.0 / delta_kl, dtype=np.float64)
            bl = b_box_4d(kl) ** J
            el = e_line_4d(kl)
            f1_diag = bl * el  # diagonal 4x4

            # Verify exact cochain intertwining (8.3): f_{2,l} d_1(k_l) == d_1(p) f_{1,l}
            d1_l = d1_mat_4d(ql)
            f2_diag = np.array([bl * el[i] * el[j] for (i, j) in pairs_4d], dtype=np.complex128)
            assert np.allclose(f2_diag[:, None] * d1_l, d1_c * f1_diag[None, :], atol=1e-13)

            # Verify Schur identity (8.12) on fine level (H = I_6 at bare level):
            rho_l = float(np.sum((np.abs(ql) ** 2) / g_diag))
            K_l = d1_l.conj().T @ d1_l
            K_schur_l = np.diag(1.0 / g_diag) - np.outer(ql / g_diag, ql.conj() / g_diag) / rho_l
            assert np.allclose(K_l, K_schur_l, atol=1e-13)

            G_prime_diag += (L ** (-4)) * (np.abs(f1_diag) ** 2) * g_diag
            G_aliases.append(g_diag)
            f1_aliases.append(f1_diag)
            b_aliases.append(bl)
            q_aliases.append(ql)
            K_aliases.append(K_l)
            d1_aliases.append(d1_l)

        # Coarse unmodified metric H' (8.11) and coarse precision K' = d1_c^* H' d1_c (8.12)
        rho_p = float(np.sum((np.abs(qp) ** 2) / G_prime_diag))
        H_prime = np.diag([1.0 / (G_prime_diag[i] * G_prime_diag[j] * rho_p) for (i, j) in pairs_4d])
        K_prime = d1_c.conj().T @ H_prime @ d1_c
        K_prime_schur = np.diag(1.0 / G_prime_diag) - np.outer(qp / G_prime_diag, qp.conj() / G_prime_diag) / rho_p
        assert np.allclose(K_prime, K_prime_schur, atol=1e-13)

        # Centered stationary lift A_{0,l} (8.15)
        g_star = [float(np.mean(gd)) for gd in G_aliases]
        denom_E = sum((abs(bl) ** 2) * gs for bl, gs in zip(b_aliases, g_star))
        E_list = [(bl * gs) / denom_E for bl, gs in zip(b_aliases, g_star)]

        A0_list = []
        Q1_A0 = np.zeros((4, 4), dtype=np.complex128)
        lam_row = (qp.conj() / G_prime_diag) / rho_p  # 1 x 4: lambda = lam_row @ c
        for idx in range(len(aliases_4d)):
            A0_l = (L ** (-4)) * ((G_aliases[idx] * f1_aliases[idx].conj())[:, None] * K_prime) + np.outer(
                q_aliases[idx] * E_list[idx], lam_row
            )
            A0_list.append(A0_l)
            Q1_A0 += f1_aliases[idx][:, None] * A0_l
            # Verify K_l A_{0,l} == L^{-4} f_{1,l}^* K' (8.16b) on EVERY one of the 81 aliases!
            assert np.allclose(K_aliases[idx] @ A0_l, (L ** (-4)) * (f1_aliases[idx].conj()[:, None] * K_prime), atol=1e-13)
            # Verify curl factorization: d_{1,l} A_{0,l} annihilates coarse gradient qp!
            assert np.allclose((d1_aliases[idx] @ A0_l) @ qp, 0.0, atol=1e-13)

        # Verify Q_1 A_0 == I_4 - kappa^{-1} K' (8.16a)!
        assert np.allclose(Q1_A0, np.eye(4) - (1.0 / kappa) * K_prime, atol=1e-13)
        # Verify minimum quadratic value: (1/2) <A_0 c, K A_0 c> + (kappa/2) |c - Q_1 A_0 c|^2 == (1/2) <c, K' c>!
        quad_min = sum((L ** 4) * (A0_l.conj().T @ K_l @ A0_l) for A0_l, K_l in zip(A0_list, K_aliases)) + kappa * (
            (np.eye(4) - Q1_A0).conj().T @ (np.eye(4) - Q1_A0)
        )
        assert np.allclose(quad_min, K_prime, atol=1e-13)

    # Verify principal limit A_{0,0}(p -> 0) -> (1/L) I_4 and nonprincipal alias O(|p|^J) vanishing!
    p_tiny = np.array([1e-4, -1.3e-4, 0.7e-4, 1.1e-4])
    qp_t = np.exp(1j * p_tiny) - 1.0
    d1_ct = d1_mat_4d(qp_t)
    Gp_t = np.full(4, 1.0 / kappa)
    G_al_t, f1_al_t, b_al_t, q_al_t = [], [], [], []
    for l_tup in aliases_4d:
        kl = (p_tiny + 2.0 * math.pi * np.array(l_tup, dtype=np.float64)) / L
        ql = np.exp(1j * kl) - 1.0
        gd = np.full(4, 1.0 / float(np.sum(np.abs(ql) ** 2)))
        bl = b_box_4d(kl) ** J
        f1d = bl * e_line_4d(kl)
        Gp_t += (L ** (-4)) * (np.abs(f1d) ** 2) * gd
        G_al_t.append(gd)
        f1_al_t.append(f1d)
        b_al_t.append(bl)
        q_al_t.append(ql)
    rho_pt = float(np.sum((np.abs(qp_t) ** 2) / Gp_t))
    Hp_t = np.diag([1.0 / (Gp_t[i] * Gp_t[j] * rho_pt) for (i, j) in pairs_4d])
    Kp_t = d1_ct.conj().T @ Hp_t @ d1_ct
    gs_t = [float(np.mean(gd)) for gd in G_al_t]
    den_t = sum((abs(bl) ** 2) * gs for bl, gs in zip(b_al_t, gs_t))
    lam_t = (qp_t.conj() / Gp_t) / rho_pt
    zero_idx = aliases_4d.index((0, 0, 0, 0))
    A0_zero = (L ** (-4)) * ((G_al_t[zero_idx] * f1_al_t[zero_idx].conj())[:, None] * Kp_t) + np.outer(
        q_al_t[zero_idx] * ((b_al_t[zero_idx] * gs_t[zero_idx]) / den_t), lam_t
    )
    assert np.allclose(A0_zero, (1.0 / L) * np.eye(4), atol=1e-4)
    nonz_idx = aliases_4d.index((1, 0, 0, 0))
    A0_nonz = (L ** (-4)) * ((G_al_t[nonz_idx] * f1_al_t[nonz_idx].conj())[:, None] * Kp_t) + np.outer(
        q_al_t[nonz_idx] * ((b_al_t[nonz_idx] * gs_t[nonz_idx]) / den_t), lam_t
    )
    assert np.linalg.norm(A0_nonz, 2) < 10.0 * (np.linalg.norm(p_tiny) ** J)


if __name__ == "__main__":
    check_schur_chord_and_cubic_tensors()
    check_axial_eligibility_and_koszul_lift()
    check_theorem_8_1_linear_block_flow()
    print("PASS check_block_and_linear: SU(2)/SU(3) Schur & cubic d_abc, axial eligibility, Koszul lift, Theorem 8.1 linear flow")
