import LatticeDag.Charges

/-!
# Without the anomaly fields the stress tensor is traceless

OA `overlap_supercharge_algebra_dec25.md`, proof of Theorem 3: "Then both are, and by (18) `∂·R = 0` and `Θ_μμ = 0`". Here from the equations of
`CurrentVariations` and `δ² = 0`. The number `a` must not be zero.
-/

noncomputable section

open Complex Matrix GoT GoT.Theory LatticeGap

namespace LatticeDag.Decay

open LatticeDag.Charges

theorem contract {M : Type} [AddCommGroup M] [Module ℂ M] (X : Fin 4 → Fin 4 → M) :
    (∑ μ, tm μ 1 0 • ∑ ν, tm ν 0 1 • X μ ν) - (∑ μ, tm μ 0 0 • ∑ ν, tm ν 1 1 • X μ ν) - (∑ μ, tm μ 1 1 • ∑ ν, tm ν 0 0 • X μ ν) +
      (∑ μ, tm μ 0 1 • ∑ ν, tm ν 1 0 • X μ ν) = (-2 : ℂ) • ∑ μ, X μ μ := by
  simp only [Fin.sum_univ_four, tm, pauli]
  simp [smul_smul, smul_add, smul_sub]
  module

theorem lc_same (μ ρ σ : Fin 4) : lc μ μ ρ σ = 0 := by
  rw [lc, neg_eq_zero]
  exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) (by ext b; simp)

theorem trace_zero {T : Theory} (la : LabelAlgebraT T) (cv : CurrentVariationsT T) (a0 : T.a ≠ 0) (h : T.rb • T.F = 0) (h' : T.r • T.Fb = 0) :
    ∑ μ, T.Θ μ μ = 0 := by
  have a0' : (T.a : ℂ) ≠ 0 := by exact_mod_cast a0
  have c3 (μ) : T.C3 μ μ = 0 := by simp [Theory.C3, lc_same]
  have one : ∑ μ, (T.Θ μ μ + (1 / 2 : ℂ) • T.C1 μ μ + (1 / 4 : ℂ) • T.C3 μ μ) = 0 := by
    have e (β β' α') : T.δb α' (T.bi (fun μ => T.J μ 0) β β') = (T.a : ℂ) • ∑ μ, tm μ β β' • ∑ ν, tm ν 0 α' • (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν) := by
      simp only [Theory.bi, map_sum, map_smul, cv.δbJ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [smul_comm]
    have e1 (β β' α') : T.δb α' (T.bi (fun μ => T.J μ 1) β β') = (T.a : ℂ) • ∑ μ, tm μ β β' • ∑ ν, tm ν 1 α' • (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν) := by
      simp only [Theory.bi, map_sum, map_smul, cv.δbJ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [smul_comm]
    have p := congrArg (T.δb 1) (cv.J_trace 0 1 0)
    have q := congrArg (T.δb 0) (cv.J_trace 0 1 1)
    rw [map_sub, map_smul, e, e1] at p q
    have k := contract fun μ ν => T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν
    have an := la.antib 0 1 T.φb
    have r0 : (2 * T.r * eps 0 1) • T.δb 1 (T.lamb 0) - (2 * T.r * eps 0 1) • T.δb 0 (T.lamb 1) = 0 := by
      have : T.δb 1 (T.lamb 0) = -T.δb 0 (T.lamb 1) := by rw [← add_eq_zero_iff_eq_neg, add_comm]; exact an
      rw [this]
      have h' : T.r • (-2 : ℂ) • T.δb 0 (T.lamb 1) = 0 := h'
      calc _ = (2 * eps 0 1) • (T.r • (-2 : ℂ) • T.δb 0 (T.lamb 1)) := by module
        _ = 0 := by rw [h', smul_zero]
    rw [← p, ← q, ← smul_sub, ← smul_sub, ← smul_sub, smul_eq_zero_iff_right a0'] at r0
    have t : (-2 : ℂ) • ∑ μ, (T.Θ μ μ + (1 / 2 : ℂ) • T.C1 μ μ + (1 / 4 : ℂ) • T.C3 μ μ) = 0 := by rw [← k, ← r0]; abel
    exact (smul_eq_zero_iff_right (by norm_num)).1 t
  have two : ∑ μ, (T.Θ μ μ - (1 / 2 : ℂ) • T.C1 μ μ + (1 / 4 : ℂ) • T.C3 μ μ) = 0 := by
    have e (β β' γ α') : T.δ γ (T.bi (fun μ => T.Jb μ α') β β') = (T.a : ℂ) • ∑ μ, tm μ β β' • ∑ ν, tm ν γ α' • (T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν) := by
      simp only [Theory.bi, map_sum, map_smul, cv.δJb, Finset.smul_sum]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [smul_comm]
    have p := congrArg (T.δ 1) (cv.Jb_trace 0 0 1)
    have q := congrArg (T.δ 0) (cv.Jb_trace 0 1 1)
    rw [map_sub, map_smul, e, e] at p q
    have k := contract fun μ ν => T.Θ μ ν - (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν
    have an := la.anti 0 1 T.φ
    have r0 : (2 * T.rb * epsd 0 1) • T.δ 1 (T.lam 0) - (2 * T.rb * epsd 0 1) • T.δ 0 (T.lam 1) = 0 := by
      have : T.δ 1 (T.lam 0) = -T.δ 0 (T.lam 1) := by rw [← add_eq_zero_iff_eq_neg, add_comm]; exact an
      rw [this]
      have h : T.rb • (2 : ℂ) • T.δ 0 (T.lam 1) = 0 := h
      calc _ = (-2 * epsd 0 1) • (T.rb • (2 : ℂ) • T.δ 0 (T.lam 1)) := by module
        _ = 0 := by rw [h, smul_zero]
    rw [← p, ← q, ← smul_sub, ← smul_sub, ← smul_sub, smul_eq_zero_iff_right a0'] at r0
    have t : (-2 : ℂ) • ∑ μ, (T.Θ μ μ - (1 / 2 : ℂ) • T.C1 μ μ + (1 / 4 : ℂ) • T.C3 μ μ) = 0 := by rw [← k, ← r0]; abel
    exact (smul_eq_zero_iff_right (by norm_num)).1 t
  have s := congrArg₂ (· + ·) one two
  simp only [c3, smul_zero, add_zero, ← Finset.sum_add_distrib] at s
  have s' : (2 : ℂ) • ∑ μ, T.Θ μ μ = 0 := by
    rw [Finset.smul_sum, ← s]
    exact Finset.sum_congr rfl fun μ _ => by module
  exact (smul_eq_zero_iff_right (by norm_num)).1 s'

end LatticeDag.Decay
