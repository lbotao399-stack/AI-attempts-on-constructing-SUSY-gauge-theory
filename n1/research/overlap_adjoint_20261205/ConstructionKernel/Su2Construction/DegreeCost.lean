import Su2Construction.DegreeData
import Su2Construction.TestSeparation
import Su2Construction.WordLift

/-! The recursion counts a factor μ for each removed pair.
Taking the degree cut later keeps the original unrestricted infimum. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {k d : ℕ}

theorem cost_nonneg (hp : 0 ≤ μ) (k : ℕ) : 0 ≤ contactCost μ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact zero_le_one
    | 1 => exact zero_le_one
    | k+2 =>
      rw [contactCost]
      exact add_nonneg (ih _ (by omega))
        (mul_nonneg (mul_nonneg (by positivity) hp) (ih _ (by omega)))

theorem cost_mono (hp : 0 ≤ μ) : Monotone (contactCost μ) := by
  apply monotone_nat_of_le_succ
  rintro (_|k)
  · exact le_rfl
  · conv_rhs => rw [contactCost]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) hp) (cost_nonneg hp _))

theorem cost_four (μ : ℝ) : contactCost μ 4 = 1 + 6*μ + 3*μ^2 := by
  norm_num [contactCost]
  ring

theorem cut_blade {I : Type} (f : Fin k → Test I) (d : ℕ) :
    degreeCut I d (blade f) = if k ≤ d then blade f else 0 := by
  rw [degreeCut,blade,ExteriorAlgebra.liftAlternating_apply_ιMulti]
  split <;> rfl

theorem cut_word (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) (d : ℕ) :
    cutSource r d (insertion r c f) = if k ≤ d then insertion r c f else 0 := by
  funext U
  simp only [cutSource,insertion,map_smul,cut_blade]
  split
  · rfl
  · simp

theorem word_degree (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
    (hk : k ≤ d) : degreeAtMost r d (insertion r c f) := by
  unfold degreeAtMost
  rw [cut_word,if_pos hk]
  exact fun _ _ => rfl

theorem all_degrees (r : FixedRegulator) (P : SourcePolynomial r) :
    degreeAtMost r (Fintype.card r.slots) P := by
  intro U _
  refine blade_span (P U) (fun p => degreeCut r.slots (Fintype.card r.slots) p = p) ?_ ?_ ?_
  · intro k f
    rw [cut_blade]
    split
    · rfl
    · exact (high_blade (by omega) f).symm
  · intro z x h
    rw [map_smul,h]
  · intro x y hx hy
    rw [map_add,hx,hy]

theorem pair_cost (hp : 0 < μ) (C : ℝ) (L : Fin (k+2) → ℝ) (j : Fin (k+1)) :
    contactCost μ k * ((C * (L 0 * L j.succ)) *
      ∏ i, (Real.sqrt μ⁻¹ * L (j.succAbove i).succ)) =
      μ * contactCost μ k * (C * ∏ i, (Real.sqrt μ⁻¹ * L i)) := by
  rw [Fin.prod_univ_succ (fun i => Real.sqrt μ⁻¹ * L i),
      Fin.prod_univ_succAbove (fun i : Fin (k+1) => Real.sqrt μ⁻¹ * L i.succ) j]
  have h : μ * Real.sqrt μ⁻¹ ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity),mul_inv_cancel₀ hp.ne']
  linear_combination -(contactCost μ k * C * L 0 * L j.succ *
    ∏ i, (Real.sqrt μ⁻¹ * L (j.succAbove i).succ)) * h

theorem cost_split (C : ℝ) (L : Fin (k+2) → ℝ) :
    Real.sqrt μ⁻¹ * L 0 * (contactCost μ (k+1) * (C *
      ∏ i : Fin (k+1), (Real.sqrt μ⁻¹ * L i.succ))) +
    (∑ _ : Fin (k+1), μ * contactCost μ k * (C * ∏ i, (Real.sqrt μ⁻¹ * L i))) =
      contactCost μ (k+2) * (C * ∏ i, (Real.sqrt μ⁻¹ * L i)) := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,contactCost.eq_3,
    Fin.prod_univ_succ (fun i => Real.sqrt μ⁻¹ * L i)]
  ring

end XuGap.Su2Construction
end
