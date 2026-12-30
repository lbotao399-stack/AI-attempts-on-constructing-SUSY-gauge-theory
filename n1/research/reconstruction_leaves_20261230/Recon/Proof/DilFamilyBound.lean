import Recon.Stmt.DilationNodes
import Recon.Proof.KernelTurned

/-! # The product of `u` and `Θ` beside a family (`FamilyBound`) -/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.Xi LatticeDag.RingSplit

namespace Recon.Flow

/-- **D4.** -/
theorem familyBound : FamilyBound := by
  intro T K ω cl rep sharp dΘ N l c ℓ fam u hu μ ν
  obtain ⟨δ, _, δ0, h⟩ := sharp
  obtain ⟨r, D, r0, r1, h⟩ := h 1
  obtain ⟨mem, -, size, word, -⟩ := h u hu (T.Θ μ ν) (dΘ μ ν)
  obtain ⟨a, ha, val⟩ := fam.value
  obtain ⟨C₀, hC₀⟩ := size 7 ℓ fam.low
  choose C ρ ρ0 hw using fun j => word (l j) (fam.good j).1 (fam.good j).2
  have self (l : Word T.L) : Turned T 1 1 l l := List.forall₂_same.2 fun p _ => ⟨by change _ = T.rot 1 _; simp, fun x x' e => by
    rw [Xi.euc_inj (x := x') (y := x) (by simpa using e)]⟩
  obtain ⟨ρ', hρ', ρ'0⟩ : ∃ t : ℝ, (∀ j, t ≤ ρ j) ∧ 0 < t :=
    (((eventually_all.2 fun j => (Iic_mem_nhds (ρ0 j) : ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ ρ j)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)).exists
  refine ⟨|C₀| + ∑ j, ‖c j‖ * |C j|, δ, min r ρ', δ0, lt_min r0 ρ'0, fun y y0 hy g hg => ?_⟩
  have d0 : 0 < ‖y‖ := norm_pos_iff.2 y0
  have d1 : ‖y‖ ≤ 1 := (hy.trans (min_le_left _ _)).trans r1
  have shape {t : ℝ} (ht : ‖y‖ ≤ t) : ((0 : E4), y) ∈ Shape 1 t := ⟨y0.symm, by simpa using ht, by simp, by simp⟩
  obtain ⟨f, hf⟩ := exists_shrinks (0 : E4)
  obtain ⟨k, hk⟩ := exists_shrinks y
  have lim : Tendsto (fun i => ∑ j, c j * (ω ((u, f i) :: (T.Θ μ ν, k i) :: l j) - ω [(u, f i), (T.Θ μ ν, k i)] * ω (l j) -
      ω ((D 0 y u (T.Θ μ ν), f i) :: l j))) atTop (𝓝 (∑ j, c j * g j - ℓ (D 0 y u (T.Θ μ ν)))) := by
    have p := (tendsto_finset_sum Finset.univ fun j _ => (hg j f k hf hk).const_mul (c j)).sub
      (tendsto_finset_sum Finset.univ fun j _ => (ha j (D 0 y u (T.Θ μ ν)) f hf).const_mul (c j))
    rw [val _ (mem 0 y)] at p
    refine p.congr fun i => ?_
    have n : ∑ j, c j * (ω [(u, f i), (T.Θ μ ν, k i)] * ω (l j)) = 0 := by
      have := congrArg (ω [(u, f i), (T.Θ μ ν, k i)] * ·) fam.number
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, n, sub_zero]
  have step (s : ℝ) (s0 : 0 < s) : ‖∑ j, c j * g j - ℓ (D 0 y u (T.Θ μ ν))‖ ≤ ∑ j, ‖c j‖ * (C j * ‖y‖ ^ δ + s) := by
    refine le_of_tendsto lim.norm ?_
    filter_upwards [eventually_all.2 fun j => hw j 1 1 (one_mem (unitary M2)) (one_mem (unitary M2)) (l j) (self _) 0 y
      (shape ((hy.trans (min_le_right _ _)).trans (hρ' j))) f k f hf hk hf s s0] with i hi
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    have := hi j
    rw [dist_zero_left] at this
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  have rest : ‖∑ j, c j * g j - ℓ (D 0 y u (T.Θ μ ν))‖ ≤ ∑ j, ‖c j‖ * (C j * ‖y‖ ^ δ) := by
    have t : Tendsto (fun s : ℝ => ∑ j, ‖c j‖ * (C j * ‖y‖ ^ δ + s)) (𝓝[>] 0) (𝓝 (∑ j, ‖c j‖ * (C j * ‖y‖ ^ δ + 0))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    simp only [add_zero] at t
    exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono step)
  have main := hC₀ 0 y (shape (hy.trans (min_le_left _ _)))
  rw [dist_zero_left, show (((7 : ℕ) : ℝ) - 1 - ((14 : ℕ) : ℝ)) / 2 + δ = δ - 4 by push_cast; ring] at main
  have pw : ‖y‖ ^ δ ≤ ‖y‖ ^ (δ - 4) := Real.rpow_le_rpow_of_exponent_ge d0 d1 (by linarith)
  have q0 : 0 ≤ ‖y‖ ^ (δ - 4) := by positivity
  calc ‖∑ j, c j * g j‖ = ‖ℓ (D 0 y u (T.Θ μ ν)) + (∑ j, c j * g j - ℓ (D 0 y u (T.Θ μ ν)))‖ := by rw [add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ |C₀| * ‖y‖ ^ (δ - 4) + ∑ j, ‖c j‖ * |C j| * ‖y‖ ^ (δ - 4) :=
      add_le_add (main.trans (mul_le_mul_of_nonneg_right (le_abs_self _) q0)) (rest.trans (Finset.sum_le_sum fun j _ => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) pw (by positivity) (abs_nonneg _)) (norm_nonneg _)))
    _ = _ := by rw [← Finset.sum_mul, ← add_mul]

example : FamilyBound := familyBound

end Recon.Flow
