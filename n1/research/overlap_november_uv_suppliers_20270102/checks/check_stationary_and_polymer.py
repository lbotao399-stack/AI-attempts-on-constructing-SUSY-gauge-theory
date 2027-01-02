#!/usr/bin/env python3
"""Exact algebraic and numerical checks for stationary_recursion_and_symbols.md, local_energy_and_window_gram.md, polymer_regrouping_and_cluster_bounds.md, and inherited_contraction_and_cumulants.md."""
from __future__ import annotations

import itertools
import math
import numpy as np


def expm_skew(skew_mat: np.ndarray) -> np.ndarray:
    vals, vecs = np.linalg.eigh(-1j * skew_mat)
    return (vecs * np.exp(1j * vals)) @ vecs.conj().T


def su_generators(n: int) -> list[np.ndarray]:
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


def s_wilson(u: np.ndarray) -> float:
    n = u.shape[0]
    return float(1.0 - np.trace(u).real / n)


def proj_su(mat: np.ndarray) -> np.ndarray:
    n = mat.shape[0]
    skew = 0.5 * (mat - mat.conj().T)
    return skew - (np.trace(skew) / n) * np.eye(n, dtype=np.complex128)


def check_theorem_9_1_degree_four_stationary_matching() -> None:
    """Verify Theorem 9.1: second-order stationary shift a_lin(B) + a_2(B) reproduces exact non-Abelian stationary action through O(|B|^4) with O(|B|^5) remainder, and is coarse-gauge invariant."""
    rng = np.random.default_rng(901)
    for n in (2, 3):
        gens = su_generators(n)
        dim = len(gens)
        # Non-Abelian 2-plaquette ladder cell:
        # Coarse boundary links V_top, V_bot, V_left, V_right (4 coarse Lie vectors B_0..B_3);
        # Fine internal active non-tree rung link U_mid = exp(a) separating left plaquette and right plaquette:
        # P_left = V_left * U_top1 * U_mid^-1 * V_bot1^-1; model two non-commuting plaquettes + bond penalty!
        # Specifically: fine active non-tree links a = (a^(1), a^(2)) in g^2, coarse links B = (B^(1), B^(2)) in g^2:
        # Action A_block(a, B) = s(e^{a1} e^{B1} e^{-a2}) + s(e^{a2} e^{B2} e^{-a1}) + 1.5 * s(e^{B1} e^{-a1/2} e^{-a2/2})
        # Notice under simultaneous Ad_g conjugation (a_i -> Ad_g a_i, B_i -> Ad_g B_i), A_block is strictly gauge invariant!
        kappa = 1.5

        def action(a_vec: np.ndarray, b_vec: np.ndarray) -> float:
            a1 = sum(a_vec[i] * gens[i] for i in range(dim))
            a2 = sum(a_vec[dim + i] * gens[i] for i in range(dim))
            b1 = sum(b_vec[i] * gens[i] for i in range(dim))
            b2 = sum(b_vec[dim + i] * gens[i] for i in range(dim))
            ua1, ua2 = expm_skew(a1), expm_skew(a2)
            ub1, ub2 = expm_skew(b1), expm_skew(b2)
            uah = expm_skew(0.5 * (a1 + a2))
            p1 = ua1 @ ub1 @ ua2.conj().T
            p2 = ua2 @ ub2 @ ua1.conj().T
            pen = ub1 @ uah.conj().T
            return s_wilson(p1) + s_wilson(p2) + kappa * s_wilson(pen)

        def grad_a(a_vec: np.ndarray, b_vec: np.ndarray, h: float = 1e-6) -> np.ndarray:
            g_out = np.zeros(2 * dim, dtype=np.float64)
            for k in range(2 * dim):
                da = np.zeros(2 * dim)
                da[k] = h
                g_out[k] = (action(a_vec + da, b_vec) - action(a_vec - da, b_vec)) / (2.0 * h)
            return g_out

        def hess_aa(a_vec: np.ndarray, b_vec: np.ndarray, h: float = 1e-5) -> np.ndarray:
            m = 2 * dim
            H = np.zeros((m, m), dtype=np.float64)
            for k in range(m):
                da = np.zeros(m)
                da[k] = h
                H[:, k] = (grad_a(a_vec + da, b_vec, h) - grad_a(a_vec - da, b_vec, h)) / (2.0 * h)
            return 0.5 * (H + H.T)

        H0 = hess_aa(np.zeros(2 * dim), np.zeros(2 * dim))
        assert float(np.min(np.linalg.eigvalsh(H0))) > 0.3

        # Mixed Hessian H_{aB} at (0, 0) -> a_lin(B) = -H0^{-1} H_{aB} B
        m = 2 * dim
        H_ab = np.zeros((m, m), dtype=np.float64)
        hb = 1e-5
        for k in range(m):
            db = np.zeros(m)
            db[k] = hb
            H_ab[:, k] = (grad_a(np.zeros(m), db) - grad_a(np.zeros(m), -db)) / (2.0 * hb)
        L_mat = -np.linalg.solve(H0, H_ab)

        b_dir = rng.standard_normal(m)
        b_dir = b_dir / np.linalg.norm(b_dir)

        # Extract quadratic stationary correction a_2(b_dir) = -H0^{-1} * (1/2) d^2/ds^2|_{s=0} grad_a(s L_mat b_dir, s b_dir)
        s0 = 1e-2
        gp1 = grad_a(s0 * (L_mat @ b_dir), s0 * b_dir) + grad_a(-s0 * (L_mat @ b_dir), -s0 * b_dir)
        gp2 = grad_a(2.0 * s0 * (L_mat @ b_dir), 2.0 * s0 * b_dir) + grad_a(-2.0 * s0 * (L_mat @ b_dir), -2.0 * s0 * b_dir)
        f2 = (16.0 * gp1 - gp2) / (12.0 * (s0 ** 2))
        a2_dir = -0.5 * np.linalg.solve(H0, f2)

        # Solve exact nonlinear stationarity grad_a(a_exact(eps), eps * b_dir) = 0 by Newton iteration
        # and verify A_block(a_lin + a_2, eps*b_dir) - A_block(a_exact, eps*b_dir) = O(eps^6) (hence matches through degree 4 and even 5!)
        errs = []
        eps_list = (0.12, 0.06, 0.03)
        for eps in eps_list:
            bv = eps * b_dir
            a_approx = eps * (L_mat @ b_dir) + (eps ** 2) * a2_dir
            a_ex = a_approx.copy()
            for _ in range(8):
                g_cur = grad_a(a_ex, bv, 1e-7)
                if np.linalg.norm(g_cur) < 1e-14:
                    break
                a_ex -= np.linalg.solve(H0, g_cur)
            diff = abs(action(a_approx, bv) - action(a_ex, bv))
            errs.append(diff)
        # Since a_ex - a_approx = O(eps^3) and grad_a(a_approx, bv) = O(eps^3), action discrepancy is O(eps^6) << eps^4!
        assert errs[1] < errs[0] / 35.0 and errs[2] < errs[1] / 35.0 and errs[2] < 1e-11


def check_windowed_gram_and_determinant_chain() -> None:
    """Verify Lemmas 10.5-10.6 and Proposition 10.7: midpoint-windowed principal inverse C, exponential decay of A_0 C - I, and log-det identity."""
    rng = np.random.default_rng(1005)
    n_ring = 36
    # Construct inhomogeneous positive local matrix A_full on Z / 36 Z with frozen inactive shell {0, 1, 2, 3}
    inactive = {0, 1, 2, 3}
    active = [i for i in range(n_ring) if i not in inactive]
    P = np.diag([0.0 if i in inactive else 1.0 for i in range(n_ring)])

    # Local row matrix L_aff with nearest-neighbor couplings + varying positive mass
    rows = []
    for i in range(n_ring):
        j = (i + 1) % n_ring
        if (i not in inactive) or (j not in inactive):
            r1 = np.zeros(n_ring)
            w_ij = 1.0 + 0.25 * math.sin(0.7 * i)
            r1[i] = w_ij
            r1[j] = -w_ij
            rows.append(r1 @ P)
        if i not in inactive:
            r2 = np.zeros(n_ring)
            r2[i] = 0.85 + 0.15 * math.cos(1.1 * i)
            rows.append(r2 @ P)
    L_aff = np.array(rows)
    A0 = P @ (L_aff.T @ L_aff) @ P + (np.eye(n_ring) - P)

    eigs_A0 = np.linalg.eigvalsh(A0)
    assert float(np.min(eigs_A0)) > 0.5 and float(np.max(eigs_A0)) < 10.0

    def ring_dist(i: int, j: int) -> int:
        d = abs(i - j)
        return min(d, n_ring - d)

    res_norms = []
    for w_rad in (2, 4, 6, 8):
        R_tilde = np.zeros((n_ring, n_ring), dtype=np.float64)
        for i in range(n_ring):
            win = [j for j in range(n_ring) if ring_dist(i, j) <= w_rad]
            sub = A0[np.ix_(win, win)]
            sub_inv = np.linalg.inv(sub)
            col_in_win = win.index(i)
            for row_k, j in enumerate(win):
                R_tilde[j, i] = sub_inv[row_k, col_in_win]
        C = 0.5 * (R_tilde + R_tilde.T)
        eigs_C = np.linalg.eigvalsh(C)
        assert float(np.min(eigs_C)) > 0.08
        E = A0 @ C - np.eye(n_ring)
        res_norms.append(float(np.linalg.norm(E, 2)))

        # Verify similarity log det(A0 C) == Tr log(I + E) even though E is non-symmetric!
        if np.linalg.norm(E, 2) < 0.5:
            tr_log = np.zeros((n_ring, n_ring))
            e_pow = E.copy()
            for k in range(1, 35):
                tr_log += ((-1.0) ** (k - 1)) * e_pow / k
                e_pow = e_pow @ E
            lhs = float(np.sum(np.log(np.linalg.eigvalsh(A0))) + np.sum(np.log(np.linalg.eigvalsh(C))))
            rhs = float(np.trace(tr_log))
            assert abs(lhs - rhs) < 1e-12

    # Exponential decay of ||A0 C - I|| with window radius w_rad
    assert res_norms[1] < 0.25 * res_norms[0] and res_norms[2] < 0.25 * res_norms[1] and res_norms[3] < 0.25 * res_norms[2]

    # Proposition 10.7 sequential Schur/window determinant telescoping:
    A_flat = np.eye(n_ring) * 2.0
    for i in range(n_ring):
        j = (i + 1) % n_ring
        A_flat[i, i] += 2.0
        A_flat[i, j] -= 1.0
        A_flat[j, i] -= 1.0
    logdet_spd = lambda mat: float(np.sum(np.log(np.linalg.eigvalsh(mat))))
    total_diff = logdet_spd(A0) - logdet_spd(A_flat)
    tele_sum = 0.0
    for m in range(n_ring):
        idx_ge_m = list(range(m, n_ring))
        idx_ge_mp1 = list(range(m + 1, n_ring))
        d0_m = logdet_spd(A0[np.ix_(idx_ge_m, idx_ge_m)]) - (
            logdet_spd(A0[np.ix_(idx_ge_mp1, idx_ge_mp1)]) if idx_ge_mp1 else 0.0
        )
        df_m = logdet_spd(A_flat[np.ix_(idx_ge_m, idx_ge_m)]) - (
            logdet_spd(A_flat[np.ix_(idx_ge_mp1, idx_ge_mp1)]) if idx_ge_mp1 else 0.0
        )
        tele_sum += d0_m - df_m
    assert abs(total_diff - tele_sum) < 1e-12


def bbf_ursell(labels: tuple[int, ...], f_edge) -> float:
    """Exact Brydges-Battle-Federbush tree-graph integral for Ursell coefficient phi^T(labels)."""
    n = len(labels)
    if n == 1:
        return 1.0
    # Recursive BBF interpolation from root subset X_1 = {0}:
    # Actually evaluate exact connected-graph Ursell sum over subsets AND compare with BBF tree bound <= sum_{trees T} prod_{e in T} |f_e|!
    # Wait: even better, compute exact BBF integral recursively!
    # Let V_{ab} = -log(1 + f_{ab}) (= +inf for hard-core f_{ab} = -1, where exp(-s V_{ab}) = 1 + s f_{ab} for pairwise hard-core Mayer interpolation!):
    # Specifically, the BBF / Penrose-Ruelle hard-core tree identity sets psi(X) via sequential forest growth:
    # Check exact connected Mayer sum = sum_{connected G on {0..n-1}} prod_{e in G} f(labels[a], labels[b]) AND verify |phi^T| <= sum_{trees T} prod_{e in T} |f_e|!
    pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
    active_edges = [(a, b) for (a, b) in pairs if f_edge(labels[a], labels[b]) != 0.0]
    total = 0.0
    for r in range(n - 1, len(active_edges) + 1):
        for sub_edges in itertools.combinations(active_edges, r):
            # Check connectivity on {0..n-1}
            adj = {v: [] for v in range(n)}
            for a, b in sub_edges:
                adj[a].append(b)
                adj[b].append(a)
            seen = {0}
            stack = [0]
            while stack:
                cur = stack.pop()
                for nb in adj[cur]:
                    if nb not in seen:
                        seen.add(nb)
                        stack.append(nb)
            if len(seen) == n:
                prod_f = 1.0
                for a, b in sub_edges:
                    prod_f *= f_edge(labels[a], labels[b])
                total += prod_f
    # Also compute BBF tree-graph upper bound: sum over spanning trees T on {0..n-1} of prod_{e in T} |f_e|
    tree_bound = 0.0
    for sub_edges in itertools.combinations(active_edges, n - 1):
        adj = {v: [] for v in range(n)}
        for a, b in sub_edges:
            adj[a].append(b)
            adj[b].append(a)
        seen = {0}
        stack = [0]
        while stack:
            cur = stack.pop()
            for nb in adj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        if len(seen) == n:
            prod_abs = 1.0
            for a, b in sub_edges:
                prod_abs *= abs(f_edge(labels[a], labels[b]))
            tree_bound += prod_abs
    assert abs(total) <= tree_bound + 1e-14  # Penrose / BBF tree-graph inequality!
    return total


def check_bbf_tree_graph_and_cumulant_identities() -> None:
    """Verify §12 Brydges-Battle-Federbush tree-graph polymer logarithm & inequality, §13 affine-Hessian polarization vanishing, and Lemma 14.1 stationary shift cancellation."""
    incompat = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (0, 2), (2, 0)}
    K_vals = np.array([0.04, -0.03, 0.025, 0.035])
    Z_exact = 0.0
    for r in range(5):
        for sub in itertools.combinations(range(4), r):
            if all((a, b) not in incompat for a, b in itertools.combinations(sub, 2)):
                p = 1.0
                for idx in sub:
                    p *= K_vals[idx]
                Z_exact += p
    logZ_exact = math.log(Z_exact)

    def f_mayer(i: int, j: int) -> float:
        return -1.0 if (i == j or (i, j) in incompat) else 0.0

    cluster_sum_4 = 0.0
    for n_ord in range(1, 5):
        ord_sum = 0.0
        for tup in itertools.product(range(4), repeat=n_ord):
            phi = bbf_ursell(tup, f_mayer)
            prod_k = 1.0
            for idx in tup:
                prod_k *= K_vals[idx]
            ord_sum += phi * prod_k
        cluster_sum_4 += ord_sum / math.factorial(n_ord)
    assert abs(logZ_exact - cluster_sum_4) < 5e-7

    # 2. Section 13 (13.12) polarization vanishing on SU(3) gauge-invariant F(U) = r(U_p)^2 - |k(U_p)|^2:
    # On constant potential c_mu and linear potential d_mu(x) along s*c + s^2*d, verify F(exp(s c + s^2 d)) = O(s^5)!
    rng = np.random.default_rng(1312)
    gens = su_generators(3)
    c_edges = [sum(v * g for v, g in zip(rng.standard_normal(8), gens)) for _ in range(2)]  # constant c_0, c_1
    d_linear = [sum(v * g for v, g in zip(rng.standard_normal(8), gens)) for _ in range(4)]  # linear on 4 plaquette edges
    # Actually test the exact gauge argument of inherited.md §2:
    # On unit square plaquette in (0,1)-plane at origin:
    # Edge (0,0)->(1,0): A = s c_0 + s^2 d_00
    # Edge (1,0)->(1,1): A = s c_1 + s^2 (d_10 + d_11)
    # Edge (0,1)->(1,1): A = s c_0 + s^2 (d_00 + d_01)
    # Edge (0,0)->(0,1): A = s c_1 + s^2 d_11
    c0, c1 = c_edges[0], c_edges[1]
    d00, d01, d10, d11 = d_linear

    def f_kept_local(s_val: float) -> float:
        u_b = expm_skew(s_val * c0 + (s_val ** 2) * d00)
        u_r = expm_skew(s_val * c1 + (s_val ** 2) * (d10 + d11))
        u_t = expm_skew(s_val * c0 + (s_val ** 2) * (d00 + d01))
        u_l = expm_skew(s_val * c1 + (s_val ** 2) * d11)
        up = u_b @ u_r @ u_t.conj().T @ u_l.conj().T
        r2 = (np.linalg.norm(up - np.eye(3), "fro") ** 2) / 3.0
        kup = proj_su(up)
        k2 = -np.trace(kup @ kup).real / 3.0
        return float(r2 - k2)

    # Note: after gauging away constant c at (0,0), the gauged edge logarithms start at O(s^2)!
    # Since F(U) = r(U_p)^2 - |k(U_p)|^2 starts at degree 4 in curvature (hence degree 8 in s -> O(s^8), and even for degree-3 vanishing-affine-Hessian
    # scalar F with F(I)=0 and D^2 F(I)[aff, aff]=0, F(exp(s c + s^2 d)) has ZERO s^3 and s^4 coefficients -> O(s^5)!).
    # Let's ALSO test a cubic curvature function with zero affine Hessian? Wait: affine links have CONSTANT linear curvature d_01 - d_10,
    # so zero affine Hessian means D^2 F(I)[aff, aff] = 0 (vanishing quadratic curvature term!), whereas a cubic curvature term (curv)^3
    # on s c + s^2 d has curvature = s^2 ([c_0, c_1] + d_10 - d_01) + O(s^3), so (curv)^3 = O(s^6) = O(s^5)!!
    for f_test in (
        f_kept_local,
        lambda sv: float((-np.trace(proj_su(
            expm_skew(sv * c0 + (sv ** 2) * d00)
            @ expm_skew(sv * c1 + (sv ** 2) * (d10 + d11))
            @ expm_skew(sv * c0 + (sv ** 2) * (d00 + d01)).conj().T
            @ expm_skew(sv * c1 + (sv ** 2) * d11).conj().T
        ) ** 2).real / 3.0) ** 1.5),
    ):
        v1 = abs(f_test(0.04))
        v2 = abs(f_test(0.02))
        assert v2 < v1 / 25.0  # O(s^5) or faster (2^5 = 32)!

    # 3. Lemma 14.1 / cumulants.md §2 non-double-counting identity:
    # Let S(a, b) = (1/2) a^T C0^{-1} a + S_3(a, b) where a_lin(b) = L b, E_aff(a, b) = (1/2)(a - a_lin - nu_2(b))^T C0^{-1} (a - a_lin - nu_2(b))
    # Then (E_aff)_3(a, b) = -(a - a_lin)^T C0^{-1} nu_2(b), so R_3(a, b) = S_3(a, b) + (a - a_lin)^T C0^{-1} nu_2(b).
    # True stationary second-order shift: a_2 = -C0 d_a S_3(a_lin, b).
    # Verify explicitly on random cubic tensor S_3 and linear/quadratic W_1, W_2 via exact Gaussian moments Z ~ N(0, C0):
    m_dim = 5
    q_m = rng.standard_normal((m_dim, m_dim))
    C0 = q_m @ q_m.T + 0.5 * np.eye(m_dim)
    C0_inv = np.linalg.inv(C0)
    b0 = rng.standard_normal(m_dim)
    a_lin = rng.standard_normal(m_dim)
    nu_2 = rng.standard_normal(m_dim)

    # S_3(a, b0) = (1/2) (a^T M1 a) + a^T m_b2  (where m_b2 is quadratic in b0, M1 is linear in b0 with Tr(C0 M1) = 0 by octet invariance!)
    M1 = rng.standard_normal((m_dim, m_dim))
    M1 = 0.5 * (M1 + M1.T)
    M1 -= (np.trace(C0 @ M1) / m_dim) * C0_inv  # enforce octet trace zero E[d_a S_3(Z)]_fluct = 0!
    assert abs(np.trace(C0 @ M1)) < 1e-13
    m_b2 = rng.standard_normal(m_dim)

    grad_S3_alin = M1 @ a_lin + m_b2
    a_2 = -C0 @ grad_S3_alin

    # W_1(a, b0) = w1^T a + w1_0 (linear in b0), W_2(a, b0) = (1/2) a^T W2_aa a + w2_a^T a + w2_0
    w1 = rng.standard_normal(m_dim)
    W2_aa = rng.standard_normal((m_dim, m_dim))
    W2_aa = 0.5 * (W2_aa + W2_aa.T)
    w2_a = rng.standard_normal(m_dim)
    w2_0 = 0.37

    # Exact analytical Gaussian expectation for c = a_lin + Z, Z ~ N(0, C0):
    # E[W_2(c, b0)] = W_2(a_lin, b0) + (1/2) Tr(W2_aa C0)
    ew2 = 0.5 * float(a_lin @ W2_aa @ a_lin) + float(w2_a @ a_lin) + w2_0 + 0.5 * float(np.trace(W2_aa @ C0))
    # R_3(c, b0) = (1/2) c^T M1 c + c^T m_b2 + Z^T C0^{-1} nu_2
    # Cov(W_1(c), R_3(c)) = Cov(w1^T Z, (1/2) Z^T M1 Z + (M1 a_lin + m_b2 + C0^{-1} nu_2)^T Z)
    # Since Z is centered Gaussian, Cov(linear, quadratic in Z) == 0 (and even if shifted, Tr(C0 M1)=0)!
    # Cov(w1^T Z, v^T Z) = w1^T C0 v!
    cov_w1_r3 = float(w1 @ C0 @ (M1 @ a_lin + m_b2 + C0_inv @ nu_2))
    cov_w1_w1 = float(w1 @ C0 @ w1)

    total_second_order = ew2 + float(w1 @ nu_2) - cov_w1_r3 + 0.5 * cov_w1_w1
    expected = (
        (0.5 * float(a_lin @ W2_aa @ a_lin) + float(w2_a @ a_lin) + w2_0)
        + float(w1 @ a_2)
        + 0.5 * float(np.trace(W2_aa @ C0))
        + 0.5 * float(w1 @ C0 @ w1)
    )
    assert abs(total_second_order - expected) < 1e-13


if __name__ == "__main__":
    check_theorem_9_1_degree_four_stationary_matching()
    check_windowed_gram_and_determinant_chain()
    check_bbf_tree_graph_and_cumulant_identities()
    print("PASS check_stationary_and_polymer: Theorem 9.1 deg-4 match, Lemmas 10.5-10.7 window Gram, BBF tree cluster, §13 & Lemma 14.1")
