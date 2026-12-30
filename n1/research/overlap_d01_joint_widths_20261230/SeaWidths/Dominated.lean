import SeaWidths.Bounded
import SeaWidths.Measurable

/-! A common integrable majorant on the original gauge space. No division by an individual configuration weight is used. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

theorem envelope_ok {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : Field s → E} (hp : Measurable p) {b : ℝ}
    (hb : ∀ U, sea s U ≠ 0 → ‖p U‖ ≤ sea s U * b)
    (hz : ∀ U, sea s U = 0 → p U = 0) :
    Integrable p (links s) := by
  refine ((sea_integrable s).mul_const b).mono' hp.aestronglyMeasurable
    (Eventually.of_forall ?_)
  intro U
  by_cases h : sea s U = 0
  · simp [hz U h,h]
  exact hb U h

include hs in
theorem weight_bound (hf : Controlled s f A) (hw : Controlled s w B) :
    Integrable (weight s f w) (links s) := by
  apply envelope_ok (s:=s) (weight_meas hs hf.meas hw.meas) (b:=A*B/s.mass)
  · intro U h
    have hu := sea_active s hs h
    rw [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sea_nonneg s hs U)]
    apply mul_le_mul_of_nonneg_left _ (sea_nonneg s hs U)
    exact (pair_bound hu _ _).trans (div_le_div_of_nonneg_right (mul_le_mul (hf.bound U hu)
      (hw.bound U hu) (norm_nonneg _) ((norm_nonneg _).trans (hf.bound U hu))) hu.2.1.le)
  · intro U h
    simp [weight,h]

include hs in
theorem cost_ok (hf : Controlled s f A) :
    Integrable (fun U => sea s U * power U s.mass (f U)) (links s) := by
  simpa only [weight,RCLike.re_to_complex,Complex.re_ofReal_mul,price_pair] using (weight_bound hs hf hf).re

include hs in
theorem second_ok (hf : Controlled s f A) :
    Integrable (fun U => sea s U * ‖col (f U)‖^2) (links s) := by
  apply envelope_ok (s:=s) (mass_ok hf) (b:=A^2)
  · intro U h
    rw [Real.norm_of_nonneg (mul_nonneg (sea_nonneg s hs U) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (control_square hf U (sea_active s hs h)) (sea_nonneg s hs U)
  · intro U h
    simp [h]

include hs in
theorem tv_ok (hf : Controlled s f A) (hw : Controlled s w B) :
    Integrable (fun U => sea s U * variation U (center U s.mass) (f U) (w U)) (links s) := by
  apply envelope_ok (s:=s) (variation_meas hs hf.meas hw.meas) (b:=A*B/s.mass)
  · intro U h
    have hu := sea_active s hs h
    rw [Real.norm_of_nonneg (mul_nonneg (sea_nonneg s hs U) (variation_nonneg _ _ _ _))]
    apply mul_le_mul_of_nonneg_left _ (sea_nonneg s hs U)
    exact (unweighted_sum hu (energy_center hu) (center_bound hu) _ _).trans
      (div_le_div_of_nonneg_right (mul_le_mul (hf.bound U hu) (hw.bound U hu)
        (norm_nonneg _) ((norm_nonneg _).trans (hf.bound U hu))) hu.2.1.le)
  · intro U h
    simp [h]

#print axioms XuGap.SeaWidths.envelope_ok
#print axioms XuGap.SeaWidths.weight_bound
#print axioms XuGap.SeaWidths.cost_ok
#print axioms XuGap.SeaWidths.second_ok
#print axioms XuGap.SeaWidths.tv_ok

end XuGap.SeaWidths
