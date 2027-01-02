#!/usr/bin/env python3
"""Exact finite checks for cell_complex_and_forest_fubini.md (§§118.1, 118.3, Lemmas 118.1-118.7)."""
from __future__ import annotations

from functools import lru_cache
from itertools import product
import numpy as np


@lru_cache(maxsize=None)
def b_open(word: tuple[int, ...]) -> int:
    if len(word) == 0:
        return 1
    for i in range(len(word) - 1):
        if word[i] == word[i + 1]:
            return 0
    return sum(b_open(word[:i] + word[i + 1:]) for i in range(len(word)))


@lru_cache(maxsize=None)
def b_cyc(word: tuple[int, ...]) -> int:
    n = len(word)
    assert n >= 2
    for i in range(n):
        if word[i] == word[(i + 1) % n]:
            return 0
    if n == 2:
        return 2
    return sum(b_cyc(word[:i] + word[i + 1:]) for i in range(n))


@lru_cache(maxsize=None)
def c_coeff(m: int, n: int) -> int:
    if m == 0 and n == 0:
        return 4
    if n == 0:
        return 4 + 2 * m
    if m == 0:
        return 4 + 2 * n
    return c_coeff(m - 1, n) + c_coeff(m, n - 1)


def check_four_color_cycle_law() -> None:
    # 1. Exact open-word insertion identity (118.3a) across all words (proper and improper) up to m+n <= 5
    for m in range(5):
        for n in range(5 - m):
            for x in product((1, 2, 3, 4), repeat=m):
                for y in product((1, 2, 3, 4), repeat=n):
                    lhs = sum(b_open(x + (b,) + y) for b in (1, 2, 3, 4))
                    rhs = c_coeff(m, n) * b_open(x) * b_open(y)
                    assert lhs == rhs, f"open mismatch at {x}, {y}: {lhs} != {rhs}"

    # 2. Exact cyclic-word insertion identity (118.3b) up to |x| = 6
    for m in range(1, 7):
        for x in product((1, 2, 3, 4), repeat=m):
            lhs = sum(b_cyc((b,) + x) for b in (1, 2, 3, 4))
            rhs = 6 * b_open(x)
            assert lhs == rhs, f"cyclic mismatch at {x}: {lhs} != {rhs}"

    # 3. Exact marginal independence of non-adjacent subsets on cycles of lengths 4, 5, 6
    for L in (4, 5, 6):
        all_words = list(product((1, 2, 3, 4), repeat=L))
        weights = np.array([b_cyc(w) for w in all_words], dtype=np.float64)
        total = weights.sum()
        assert total > 0
        probs = weights / total
        # Test non-adjacent subsets A1={0}, A2={2} (for L=4) and A1={0,1}, A2={3} (for L=5,6)
        subsets = [((0,), (2,))] if L == 4 else [((0,), (2,)), ((0, 1), (3,))]
        for a1, a2 in subsets:
            joint = {}
            m1 = {}
            m2 = {}
            for w, p in zip(all_words, probs):
                k1 = tuple(w[i] for i in a1)
                k2 = tuple(w[i] for i in a2)
                joint[(k1, k2)] = joint.get((k1, k2), 0.0) + p
                m1[k1] = m1.get(k1, 0.0) + p
                m2[k2] = m2.get(k2, 0.0) + p
            max_err = max(abs(joint.get((k1, k2), 0.0) - m1[k1] * m2[k2]) for k1 in m1 for k2 in m2)
            assert max_err < 1e-15, f"gap independence failed on L={L}: {max_err}"


def check_face_cutting_complex() -> None:
    # Verify dimensional face-cutting descent in 2D with 3 overlapping cubes of unequal widths
    # Parent boxes: (rank, (x0, x1), (y0, y1))
    parents_2d = [
        (1, (0, 6), (0, 6)),
        (2, (3, 10), (2, 8)),
        (3, (5, 11), (4, 11)),
    ]

    def intersects(b1, b2):
        return max(b1[0][0], b2[0][0]) <= min(b1[0][1], b2[0][1]) and max(b1[1][0], b2[1][0]) <= min(b1[1][1], b2[1][1])

    kept_2d = set()
    for r, bx, by in parents_2d:
        xs = sorted({bx[0], bx[1]} | {e for r2, bx2, by2 in parents_2d if intersects((bx, by), (bx2, by2)) for e in bx2 if bx[0] <= e <= bx[1]})
        ys = sorted({by[0], by[1]} | {e for r2, bx2, by2 in parents_2d if intersects((bx, by), (bx2, by2)) for e in by2 if by[0] <= e <= by[1]})
        for ix in range(len(xs) - 1):
            for iy in range(len(ys) - 1):
                px = (xs[ix], xs[ix + 1])
                py = (ys[iy], ys[iy + 1])
                mx, my = 0.5 * (px[0] + px[1]), 0.5 * (py[0] + py[1])
                containing = [r2 for r2, bx2, by2 in parents_2d if bx2[0] < mx < bx2[1] and by2[0] < my < by2[1]]
                if min(containing) == r:
                    kept_2d.add((px, py))

    # Verify pairwise disjoint interiors and exact area coverage of union of parents
    kept_list = sorted(kept_2d)
    for i in range(len(kept_list)):
        for j in range(i + 1, len(kept_list)):
            ax, ay = kept_list[i]
            bx, by = kept_list[j]
            overlap = (max(ax[0], bx[0]) < min(ax[1], bx[1])) and (max(ay[0], by[0]) < min(ay[1], by[1]))
            assert not overlap, f"overlapping 2D interiors: {kept_list[i]} vs {kept_list[j]}"

    # Check every unit lattice square inside any parent belongs to a unique kept 2-cell
    for x in range(-1, 12):
        for y in range(-1, 12):
            mx, my = x + 0.5, y + 0.5
            in_parent = any(bx[0] < mx < bx[1] and by[0] < my < by[1] for _, bx, by in parents_2d)
            owners = [c for c in kept_list if c[0][0] < mx < c[0][1] and c[1][0] < my < c[1][1]]
            assert (len(owners) == 1) == in_parent


def exterior_operator(mat: np.ndarray) -> tuple[np.ndarray, list[tuple[int, ...]]]:
    """Construct full Fock second quantization Gamma(mat) and basis tuples."""
    n = mat.shape[0]
    basis = [()]
    for k in range(1, n + 1):
        from itertools import combinations
        basis.extend(combinations(range(n), k))
    idx = {b: i for i, b in enumerate(basis)}
    dim = len(basis)
    out = np.zeros((dim, dim), dtype=np.complex128)
    out[0, 0] = 1.0
    for col_tuple in basis[1:]:
        sub_cols = mat[:, col_tuple]
        k = len(col_tuple)
        for row_tuple in basis:
            if len(row_tuple) == k:
                sub = sub_cols[row_tuple, :]
                out[idx[row_tuple], idx[col_tuple]] = sub[0, 0] if k == 1 else np.linalg.eigvals(sub).prod()
    return out, basis


def fock_create(vec: np.ndarray, basis: list[tuple[int, ...]]) -> np.ndarray:
    idx = {b: i for i, b in enumerate(basis)}
    dim = len(basis)
    n = len(vec)
    op = np.zeros((dim, dim), dtype=np.complex128)
    for col_tuple, col_i in idx.items():
        for m in range(n):
            if abs(vec[m]) < 1e-16 or m in col_tuple:
                continue
            pos = sum(1 for x in col_tuple if x < m)
            new_tuple = tuple(sorted(col_tuple + (m,)))
            op[idx[new_tuple], col_i] += ((-1) ** pos) * vec[m]
    return op


def fock_annihilate(vec: np.ndarray, basis: list[tuple[int, ...]]) -> np.ndarray:
    # Antilinear in vec: a(vec) = (a^dagger(vec))^*
    return fock_create(vec, basis).conj().T


def check_forest_bra_and_fubini() -> None:
    rng = np.random.default_rng(20270102)
    # Coarse modes: 2 plus modes (0,1), 2 minus modes (2,3) -> 4 coarse modes
    # Fine modes: 4 plus modes (0,1 retained; 2,3 discarded), 4 minus modes (4,5 retained; 6,7 discarded) -> 8 fine modes
    # Relabeling pi: random permutation unitary on 8 fine modes
    perm = [2, 0, 5, 1, 6, 3, 7, 4]
    pi = np.zeros((8, 8), dtype=np.complex128)
    for i, p in enumerate(perm):
        pi[i, p] = 1.0

    # Random invertible spin-block-diagonal stencil B on cell coordinates (4 plus + 4 minus)
    B_plus = np.eye(4) + 0.25 * (rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4)))
    B_minus = np.eye(4) + 0.25 * (rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4)))
    B = np.zeros((8, 8), dtype=np.complex128)
    B[:4, :4] = B_plus
    B[4:, 4:] = B_minus

    R = np.zeros((8, 8), dtype=np.complex128)
    R[:4, :4] = np.linalg.inv(B_plus)
    R[4:, 4:] = B_minus.conj().T

    _, coarse_basis = exterior_operator(np.eye(4))
    _, fine_basis = exterior_operator(np.eye(8))
    c_idx = {b: i for i, b in enumerate(coarse_basis)}
    f_idx = {b: i for i, b in enumerate(fine_basis)}

    # Isometry J: coarse Fock (modes 0,1 plus; 2,3 minus) -> cell Fock (retained 0,1 plus, 4,5 minus; discarded plus 2,3 filled!)
    omega_disc = np.zeros(len(fine_basis), dtype=np.complex128)
    omega_disc[f_idx[(2, 3)]] = 1.0
    I_map = np.zeros((8, 4), dtype=np.complex128)
    I_map[0, 0] = 1.0
    I_map[1, 1] = 1.0
    I_map[4, 2] = 1.0
    I_map[5, 3] = 1.0

    J = np.zeros((len(fine_basis), len(coarse_basis)), dtype=np.complex128)
    for b_tuple, ci in c_idx.items():
        state = omega_disc.copy()
        for m in reversed(b_tuple):
            # Apply creation in order i_1 < ... < i_p: product a^dagger(I e_{i_1}) ... a^dagger(I e_{i_p}) omega_disc
            state = fock_create(I_map[:, m], fine_basis) @ state
        J[:, ci] = state
    assert np.allclose(J.conj().T @ J, np.eye(len(coarse_basis)), atol=1e-13)

    omega_plus_coarse = np.zeros(len(coarse_basis), dtype=np.complex128)
    omega_plus_coarse[c_idx[(0, 1)]] = 1.0

    # Fine plus modes before pi: whichever columns map under pi to {0,1,2,3}
    fine_plus_indices = tuple(sorted(perm[i] for i in range(4)))
    omega_plus_fine = np.zeros(len(fine_basis), dtype=np.complex128)
    omega_plus_fine[f_idx[fine_plus_indices]] = 1.0

    gamma_pi, _ = exterior_operator(pi)
    omega_cell = gamma_pi @ omega_plus_fine
    j_omega = J @ omega_plus_coarse
    sigma = np.vdot(j_omega, omega_cell)
    assert abs(abs(sigma) - 1.0) < 1e-13 and np.allclose(omega_cell, sigma * j_omega)

    gamma_R, _ = exterior_operator(R)
    delta_f = np.vdot(omega_cell, gamma_R @ omega_cell)
    assert np.allclose(delta_f, np.linalg.det(R[:4, :4]), atol=1e-12)

    # Wave matrix D = (P_+ - 1/2) Q on coarse space (Hermitian, so expm via eigh)
    Q_gen = np.array([[0.2, 0.05j], [-0.05j, -0.15]], dtype=np.complex128)
    D = np.zeros((4, 4), dtype=np.complex128)
    D[:2, :2] = 0.5 * Q_gen
    D[2:, 2:] = -0.5 * Q_gen

    def herm_exp(h_mat: np.ndarray) -> np.ndarray:
        vals, vecs = np.linalg.eigh(h_mat)
        return (vecs * np.exp(vals)) @ vecs.conj().T

    gamma_emD, _ = exterior_operator(herm_exp(-D))
    N_D = gamma_emD / np.vdot(omega_plus_coarse, gamma_emD @ omega_plus_coarse)

    C_f = N_D @ J.conj().T @ gamma_R @ gamma_pi / (sigma * delta_f)

    # Lemma 118.5(1): <Omega_{+,s}, C_f v> = <Omega_{+,s+1}, v> for random fine kets v
    for _ in range(5):
        v = rng.standard_normal(len(fine_basis)) + 1j * rng.standard_normal(len(fine_basis))
        lhs = np.vdot(omega_plus_coarse, C_f @ v)
        rhs = np.vdot(omega_plus_fine, v)
        assert abs(lhs - rhs) < 1e-12, f"bra preservation failed: {lhs} vs {rhs}"

    # Lemma 118.5(2): F C_f v = C_f F_f^sharp v using B (and NEVER B^{-1}!)
    z_plus = np.array([0.4 - 0.3j, -0.7 + 0.2j, 0.0, 0.0], dtype=np.complex128)
    z_minus = np.array([0.0, 0.0, 0.5 + 0.1j, -0.3 + 0.6j], dtype=np.complex128)
    F_coarse = fock_create(z_plus, coarse_basis) @ fock_annihilate(z_minus, coarse_basis)

    sub_plus = pi.conj().T @ (B @ (I_map @ (herm_exp(D) @ z_plus)))
    sub_minus = pi.conj().T @ (B @ (I_map @ (herm_exp(-D) @ z_minus)))
    F_sharp = fock_create(sub_plus, fine_basis) @ fock_annihilate(sub_minus, fine_basis)
    assert np.allclose(F_coarse @ C_f, C_f @ F_sharp, atol=1e-12)

    # Proposition 118.6 & Lemma 118.7: two-block factorized forest/link ensemble Fubini & separated even factorization
    F1_c = fock_create(np.array([1.0, 0.0, 0.0, 0.0]), coarse_basis) @ fock_annihilate(np.array([0.0, 0.0, 1.0, 0.0]), coarse_basis)
    F2_c = fock_create(np.array([0.0, 1.0, 0.0, 0.0]), coarse_basis) @ fock_annihilate(np.array([0.0, 0.0, 0.0, 1.0]), coarse_basis)
    # Independent block diagonal perturbations B^(a) on block 1 (indices 0,2,4,6) and B^(b) on block 2 (indices 1,3,5,7)
    b1_choices = [1.0, 0.85 + 0.1j]
    b2_choices = [1.0, 1.12 - 0.08j]
    v_ket = rng.standard_normal(len(fine_basis)) + 1j * rng.standard_normal(len(fine_basis))

    H_s = np.zeros(len(coarse_basis), dtype=np.complex128)
    Ts_1 = np.zeros_like(F_sharp)
    Ts_2 = np.zeros_like(F_sharp)
    Ts_12 = np.zeros_like(F_sharp)
    for c1 in b1_choices:
        for c2 in b2_choices:
            w_prob = 0.25
            B_loc = np.eye(8, dtype=np.complex128)
            for idx_1 in (0, 2, 4, 6):
                B_loc[idx_1, idx_1] = c1
            for idx_2 in (1, 3, 5, 7):
                B_loc[idx_2, idx_2] = c2
            R_loc = np.eye(8, dtype=np.complex128)
            R_loc[:4, :4] = np.linalg.inv(B_loc[:4, :4])
            R_loc[4:, 4:] = B_loc[4:, 4:].conj().T
            gR_loc, _ = exterior_operator(R_loc)
            df_loc = np.vdot(omega_cell, gR_loc @ omega_cell)
            Cf_loc = J.conj().T @ gR_loc / (sigma * df_loc)  # pi=I, D=0 here
            H_s += w_prob * (Cf_loc @ (gamma_pi @ v_ket))

            s1p = B_loc @ (I_map @ np.array([1.0, 0.0, 0.0, 0.0]))
            s1m = B_loc @ (I_map @ np.array([0.0, 0.0, 1.0, 0.0]))
            s2p = B_loc @ (I_map @ np.array([0.0, 1.0, 0.0, 0.0]))
            s2m = B_loc @ (I_map @ np.array([0.0, 0.0, 0.0, 1.0]))
            f1_s = fock_create(s1p, fine_basis) @ fock_annihilate(s1m, fine_basis)
            f2_s = fock_create(s2p, fine_basis) @ fock_annihilate(s2m, fine_basis)
            Ts_1 += w_prob * f1_s
            Ts_2 += w_prob * f2_s
            Ts_12 += w_prob * (f1_s @ f2_s)

    # Exact separated product factorization Ts(F1 F2) = (Ts F1)(Ts F2)
    assert np.allclose(Ts_12, Ts_1 @ Ts_2, atol=1e-13)
    # Exact Fubini Z_s = Z_{s+1} and E_s(F1 F2) = E_{s+1}(Ts(F1 F2))
    v_cell = gamma_pi @ v_ket
    Z_s = np.vdot(omega_plus_coarse, H_s)
    Z_sp1 = np.vdot(omega_cell, v_cell)
    assert abs(Z_s - Z_sp1) < 1e-12
    E_s = np.vdot(omega_plus_coarse, (F1_c @ F2_c) @ H_s) / Z_s
    E_sp1 = np.vdot(omega_cell, Ts_12 @ v_cell) / Z_sp1
    assert abs(E_s - E_sp1) < 1e-12


if __name__ == "__main__":
    check_four_color_cycle_law()
    check_face_cutting_complex()
    check_forest_bra_and_fubini()
    print("PASS check_cell_and_fubini: (118.3) 4-color gap independence, polyhedral face-cutting, Lemma 118.5-118.7 Fubini")
