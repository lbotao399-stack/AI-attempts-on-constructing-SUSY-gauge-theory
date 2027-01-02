import BlockNoise.Law

/-! Explicit finite-volume upper and lower envelopes shared by all predictor outcomes. The exponential price depends on the physical bond count. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable (β κ : ℝ) {m : ℕ}

theorem weight_bound (h : 0 ≤ β*κ) (u : SU2) :
    Real.exp (-(β*κ)*2) ≤ weight β κ u ∧ weight β κ u ≤ 1 := by
  have a := pow_le_pow_left₀ (show 0 ≤ chord u from Real.sqrt_nonneg _) (TreeSlice.diameter u) 2
  constructor
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith only [a]) (neg_nonpos.mpr h)
  · exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by positivity))

def lower (m : ℕ) := (Real.exp (-(β*κ)*2) / normalizer β κ)^Fintype.card (Link m)

def upper (m : ℕ) := (1 / normalizer β κ)^Fintype.card (Link m)

theorem floor_pos (m : ℕ) : 0 < lower β κ m :=
  pow_pos (div_pos (Real.exp_pos _) (positive _ _)) _

theorem law_bounds (h : 0 ≤ β*κ) (Q V : Config m) :
    lower β κ m ≤ law β κ Q V ∧ law β κ Q V ≤ upper β κ m := by
  have p := (positive β κ).le
  have e (r : ℝ) : r ^ Fintype.card (Link m) = ∏ _i : Link m, r :=
    by rw [Finset.prod_const,Finset.card_univ]
  rw [lower,upper,e,e,law]
  constructor
  · exact Finset.prod_le_prod (fun _ _ => div_nonneg (Real.exp_pos _).le p) fun _ _ =>
      div_le_div_of_nonneg_right (weight_bound β κ h _).1 p
  · exact Finset.prod_le_prod (fun _ _ => div_nonneg (Real.exp_pos _).le p) fun _ _ =>
      div_le_div_of_nonneg_right (weight_bound β κ h _).2 p

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.weight_bound
#print axioms XuGap.BlockNoise.lower
#print axioms XuGap.BlockNoise.upper
#print axioms XuGap.BlockNoise.floor_pos
#print axioms XuGap.BlockNoise.law_bounds
