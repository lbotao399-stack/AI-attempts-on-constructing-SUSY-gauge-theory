import Su2Construction.DressData
import Su2Construction.Tail
import XuGap.WardGramNorm

/-! The one-row calculation follows XuGap.WardGram.len_mul, here on
the original slot type, before ordering. No volume factor occurs. -/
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

variable {n k : ℕ} [NeZero n]
variable {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
  {C : ℝ} {L : Fin k → ℝ}


theorem row_operator {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (v : I → ℂ) : len (v ᵥ* A) ≤ ‖A‖ * len v := by
  let F := Matrix.of (fun _ : Fin 1 => v)
  have h := energy_right F A
  rw [energy_rows,energy_rows,Fin.sum_univ_one,Fin.sum_univ_one] at h
  have he : (F * A) 0 = v ᵥ* A := by
    funext j
    rw [Matrix.mul_apply_eq_vecMul]
    rfl
  rw [he] at h
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (len_nonneg _))
  rw [mul_pow]
  exact h

theorem overlap_contraction (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) :
    ‖overlap U‖ ≤ 1 := by
  have hu := ActualU1MatrixSpectralU01.unitary_norm _
    (ActualU2GaugeMass.overlap_unitary_factor β U h)
  rw [overlap,norm_smul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  have hh := norm_add_le (1:Op n) (chir * polarity (wilsonH U))
  rw [norm_one,hu] at hh
  linarith

theorem polynomial_bound (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) (d : ℕ) :
    ‖partialOverlap d U‖ ≤ 1 + 256*(1023/1024:ℝ)^d := by
  calc
    _ = ‖overlap U - (overlap U - partialOverlap d U)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans
      (add_le_add (overlap_contraction β U h) (overlap_tail β U h d))

theorem overlap_representative (β : ℝ) :
    ∃ A : Config n → Op n, Continuous A ∧ ∀ U, gaugeDensity β U ≠ 0 → A U = overlap U := by
  refine ⟨fun U => (1/2:ℂ) • (1 + chir * polarityExtension (wilsonH U)),
    continuous_const.smul (continuous_const.add (continuous_const.mul
      (polarityExtension_continuous.comp wilsonH_continuous))),?_⟩
  intro U h
  dsimp only
  rw [polarityExtension_eq_actual β U (actual_slack_admitted β U h)]
  rfl

theorem polynomial_continuous (d : ℕ) :
    Continuous (partialOverlap (n:=n) d) := by
  have hs : Continuous (fun U : Config n => slack (wilsonH U)) :=
    continuous_const.sub (continuous_const.smul (wilsonH_continuous.pow 2))
  unfold partialOverlap
  exact continuous_const.smul (continuous_const.add (continuous_const.mul
    ((continuous_const.smul wilsonH_continuous).mul
      (continuous_finset_sum _ (fun j _ => continuous_const.smul (hs.pow j))))))

theorem row_measurable (A : r.gaugeConfig → Op r.geometry.n)
    (ha : Continuous A) (v : SourceRow r) (hv : Measurable v) :
    Measurable (fun U => v U ᵥ* A U) := by
  refine measurable_pi_iff.mpr fun j => ?_
  simp only [Matrix.vecMul,dotProduct]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pi_iff.mp hv i).mul
      ((continuous_apply j).comp ((continuous_apply i).comp ha)).measurable

end XuGap.Su2Construction
end
