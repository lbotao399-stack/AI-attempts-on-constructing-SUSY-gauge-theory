import XuGap.Sprint26ResponseGap
import Mathlib.Tactic.FieldSimp

/-!
# From the source mixed test to the actual two-column receiver

Use the bounds already on F after the transfer in BandCount. No change
of stencil, trial subspace, spectral projection or charged reader occurs.
-/
noncomputable section
namespace XuGap.Sprint26
open scoped InnerProductSpace
open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {A B P F : Submodule ℂ E} {n t ε : ℝ}

theorem plus_entry {p : E} (hp : p ∈ P) (F : Submodule ℂ E) (b : E) :
    ⟪p, overlap P F b⟫_ℂ = ⟪p, pr P (pr F b)⟫_ℂ := by
  rw [overlap_apply, inner_add_right, ← pr_symm Pᗮ,
    pr_zero.mpr (P.le_orthogonal_orthogonal hp), inner_zero_left, add_zero]

/-- Exact comparison of the plus trial reading to the moving receiver.
The regular-column correction costs 6t² in the source normalization. -/
theorem charged_mixed (hn : 1 ≤ n) (ht : 0 ≤ t) (minus : B ≤ Pᗮ)
    (high : ∀ w ∈ Bᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*n*‖pr Fᗮ w‖)
    {b p : E} (hb : b ∈ B) (hp : p ∈ P)
    (lowB : n * ‖pr Fᗮ b‖ ≤ t * ‖b‖) (lowA : n * ‖pr F p‖ ≤ t * ‖p‖) :
    n * ‖⟪p, overlap P F b⟫_ℂ‖ ≤
      (n * ‖pr (receiver P F B) (pr F b)‖ + 6*t^2*‖b‖) * ‖p‖ := by
  have np : 0 < n := by linarith
  have cp : 0 < 1/(6*n) := by positivity
  have cap : 1/(6*n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h : ∀ w ∈ Bᗮ ⊓ Pᗮ, 1/(6*n) * ‖w‖ ≤ ‖pr Fᗮ w‖ := by
    intro w hw
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact high w hw
  let R := (F ⊓ Bᗮ).map (pr P)
  let y := pr P (pr F b)
  let K := receiver P F B
  have yr : ‖y‖ ≤ ‖pr Fᗮ b‖ := by
    have e := pr_contract P (pr Fᗮ b)
    rw [pr_other F, map_sub, pr_zero.mpr (minus hb), zero_sub, norm_neg, ← pr_other F] at e
    exact e
  have k : Rᗮ ⊓ P = K := read_missing _ _
  have m : pr Rᗮ y ∈ K := by
    rw [← k]
    exact ⟨pr_mem _ _, pr_rest (read_le _ _) (pr_mem _ _)⟩
  have proj : pr K (pr F b) = pr Rᗮ y := by
    rw [← pr_nested (show K ≤ P from inf_le_right) (pr F b)]
    change pr K y = _
    rw [← pr_nested (show K ≤ Rᗮ from k ▸ inf_le_left) y, pr_self m]
  obtain ⟨u, hu, eu⟩ := (show pr R y ∈ (F ⊓ Bᗮ).map (pr P) from pr_mem _ _)
  have ub := regular_floor minus cp cap h u hu
  rw [one_div, inv_mul_le_iff₀ (by positivity), eu] at ub
  have uprice : ‖u‖ ≤ 6*t*‖b‖ := by
    have z := mul_le_mul_of_nonneg_left ((pr_contract R y).trans yr) np.le
    linarith only [ub, z, lowB]
  have ep : ⟪p,pr R y⟫_ℂ = ⟪pr F p,u⟫_ℂ := by
    rw [← eu, ← pr_symm P, pr_self hp, pr_symm F, pr_self hu.1]
  have triangle : ‖⟪p,y⟫_ℂ‖ ≤ ‖pr F p‖ * ‖u‖ + ‖p‖ * ‖pr Rᗮ y‖ := by
    have e := congrArg (fun z => ⟪p,z⟫_ℂ) (pr_split R y)
    dsimp only at e
    rw [inner_add_right, ep] at e
    rw [← e]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [plus_entry hp]
  change n * ‖⟪p,y⟫_ℂ‖ ≤ (n * ‖pr K (pr F b)‖ + 6*t^2*‖b‖) * ‖p‖
  rw [proj]
  have z := mul_le_mul lowA uprice (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left triangle np.le, z]

/-- A direct specialization of SignalBound.responseBound and smallShift.
The price ε/(64n) is obtained using the actual regular high test. -/
theorem charged_floor (hn : 1 ≤ n) (ht : 0 ≤ t)
    (small : 12*(ε+32*t)*t ≤ ε) (plus : A ≤ P) (minus : B ≤ Pᗮ)
    (high : ∀ w ∈ Bᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*n*‖pr Fᗮ w‖)
    (lowB : ∀ b ∈ B, n * ‖pr Fᗮ b‖ ≤ t * ‖b‖)
    (lowA : ∀ p ∈ A, n * ‖pr F p‖ ≤ t * ‖p‖)
    (signal : ∀ b ∈ B, ∀ r : ℝ, (∀ p ∈ A, n * ‖⟪p, overlap P F b⟫_ℂ‖ ≤ r * ‖p‖) →
      ε * ‖b‖ ≤ 32*r) :
    ∀ b ∈ B, (ε/(64*n)*(1+12*t)) * ‖b‖ ≤ ‖pr (receiver P F B) (pr F b)‖ := by
  intro b hb
  have np : 0 < n := by linarith
  have e := signal b hb _ (fun p hp =>
    charged_mixed hn ht minus high hb (plus hp) (lowB b hb) (lowA p hp))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [e, mul_le_mul_of_nonneg_right small (norm_nonneg b)]

end XuGap.Sprint26
end

#print axioms XuGap.Sprint26.plus_entry
#print axioms XuGap.Sprint26.charged_mixed
#print axioms XuGap.Sprint26.charged_floor
