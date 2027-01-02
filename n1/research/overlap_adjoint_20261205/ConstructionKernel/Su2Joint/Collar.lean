import XuGap.ActualU2GaugeMass
import XuGap.ActualU1GaugeAdmissionU01
import Su2Joint.Volume

/-! The genuine two-bump convolution costs at most exp(-2) per unoriented plaquette on unit-mass Haar. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU1GaugeAdmissionU01 ActualU2GaugeMass

theorem bump_bound (u : SU2) : cutoffBump (fundamental u) ≤ Real.exp (-1) := by
  unfold cutoffBump
  split
  next h =>
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact (one_le_inv₀ (sub_pos.mpr h)).mpr
      (sub_le_self _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (fundamental_trace_le u))))
  exact (Real.exp_pos _).le

theorem collar_bound (u : SU2) : collar (fundamental u) ≤ Real.exp (-2) := by
  unfold collar
  have hb : (∫ _ : SU2, Real.exp (-2) ∂gaugeHaar) = Real.exp (-2) := by simp
  apply le_trans _ hb.le
  apply integral_mono_of_nonneg (Eventually.of_forall fun v =>
    mul_nonneg (bump_nonnegative _) (bump_nonnegative _)) (integrable_const _)
  apply Eventually.of_forall
  intro v
  have h := mul_le_mul (bump_bound v) (bump_bound (u⁻¹*v)) (bump_nonnegative _)
    (Real.exp_pos _).le
  rw [← Real.exp_add,show (-1:ℝ) + -1 = -2 by norm_num] at h
  exact h

theorem plaquette_bound {β : ℝ} (hβ : 0 ≤ β) (u : SU2) :
    plaquetteWeight β (fundamental u) ≤ Real.exp (β - 2) := by
  rw [plaquetteWeight,sub_eq_add_neg,Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (collar_bound u)
    (collar_nonnegative _) (Real.exp_pos _).le
  nlinarith [fundamental_trace_le u]

theorem plaquette_pos (β : ℝ) (u : Mat2) : 0 ≤ plaquetteWeight β u :=
  mul_nonneg (Real.exp_pos _).le (collar_nonnegative _)

theorem six_planes (x : ℝ) :
    (∏ μ : Fin 4, ∏ ν : Fin 4, if μ < ν then x else 1) = x^6 := by
  simp only [Fin.prod_univ_four]
  change (1*x*x*x)*(1*1*x*x)*(1*1*1*x)*(1*1*1*1) = x^6
  ring

theorem gauge_bound [NeZero n] {β : ℝ} (hβ : 0 ≤ β) (U : Config n) :
    gaugeDensity β U ≤ Real.exp ((6*β - 12) * (n:ℝ)^4) := by
  calc
    _ ≤ ∏ _ : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4, if μ<ν then Real.exp (β-2) else 1 := by
      apply Finset.prod_le_prod
      · exact fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          ite_nonneg (plaquette_pos _ _) zero_le_one
      intro x _
      apply Finset.prod_le_prod
      · exact fun _ _ => Finset.prod_nonneg fun _ _ => ite_nonneg (plaquette_pos _ _) zero_le_one
      intro μ _
      apply Finset.prod_le_prod (fun _ _ => ite_nonneg (plaquette_pos _ _) zero_le_one)
      intro ν _
      split
      · rw [← plaquette_group_matrix]
        exact plaquette_bound hβ _
      exact le_rfl
    _ = _ := by
      simp only [six_planes,Finset.prod_const,Finset.card_univ,
        Fintype.card_congr (siteOrder n),Fintype.card_fin,← Real.exp_nat_mul]
      push_cast
      congr 1
      ring

end XuGap.Su2Construction.Joint
end
