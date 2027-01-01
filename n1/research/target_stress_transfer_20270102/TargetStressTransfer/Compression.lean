import TargetStressTransfer.Average
import TargetStressTransfer.Separation

/-! A single compressed point yields coherent real-time smears at every cutoff. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate
theorem move_star {S : Op} (h : star S = S) (v w : H) :
    ⟪v,S w⟫_ℂ = ⟪S v,w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun T : Op => ⟪T v,w⟫_ℂ) h

theorem entry_compressed (F : ℝ) (A : Op) (v w : H) :
    entry U (band U F * A * band U F) v w =
      entry U A (band U F v) (band U F w) := by
  funext x
  simp only [entry,mul_apply_eq_comp,move_star (band_star U F),translated_band]

theorem average_compressed (F : ℝ) (A : Op) (f : GoT.Test) :
    band U F * average U A f * band U F = average U (band U F * A * band U F) f := by
  ext w
  apply ext_inner_left ℂ
  intro v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,move_star (band_star U _),average_entry,
    average_entry,entry_compressed]

theorem coherent_average {D : ℝ → Op} (h : Compress (band U) D) (f : GoT.Test) :
    Compress (band U) (fun E => average U (D E) f) := by
  intro x y p q
  rw [average_compressed,h _ _ p q]

omit [CompleteSpace H] in
theorem scalar_integrable (A : Op) (v w : H) (f : GoT.Test) :
    Integrable (fun x => f x * entry U A v w x) := by
  have t : Continuous (entry U A v w) :=
    ((U.trans_continuous v).comp continuous_neg).inner
      (A.continuous.comp ((U.trans_continuous w).comp continuous_neg))
  refine (f.integrable.norm.mul_const (‖v‖ * (‖A‖*‖w‖))).mono'
    (f.continuous.mul t).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (entry_bound U _ _ _ _) (norm_nonneg _)

theorem average_change (A : Op) (F : ℝ) (μ : Fin 4) (f : GoT.Test) :
    changeBy (momentum U F μ) (average U A f) =
      average U (changeBy (momentum U F μ) A) f := by
  ext w
  apply ext_inner_left ℂ
  intro v
  rw [changeBy,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_right,
    move_star (momentum_star U _ _),average_entry,average_entry,average_entry,
    ← integral_sub (scalar_integrable U _ _ _ _) (scalar_integrable U _ _ _ _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [entry,changeBy,sub_apply,mul_apply_eq_comp,inner_sub_right,mul_sub,
    move_star (momentum_star U F μ)]
  simp only [momentum,smear_trans]

end
end TargetStressTransfer

#print axioms TargetStressTransfer.move_star
#print axioms TargetStressTransfer.entry_compressed
#print axioms TargetStressTransfer.average_compressed
#print axioms TargetStressTransfer.coherent_average
#print axioms TargetStressTransfer.scalar_integrable
#print axioms TargetStressTransfer.average_change
