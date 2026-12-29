import XuGap.WindowDraw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Absolute integrals and bounded tests on the same law

Only the fine variation cost and the cost of the uncut sublists
need to be integrable. The norm is taken inside the gauge integral.
-/

noncomputable section
open MeasureTheory
namespace XuGap.Measured.Window

variable {Ω R : Type*} [MeasurableSpace Ω] [NormedField R] {μ : Measure Ω}

theorem integrate_cost (f : Ω → R) {e W : Ω → ℝ} {P Q : ℝ}
    (hf : AEStronglyMeasurable f μ)
    (he : Integrable e μ) (hw : Integrable W μ)
    (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ P * e z + Q * W z) :
    Integrable f μ ∧ (∫ z, ‖f z‖ ∂μ) ≤ P * (∫ z, e z ∂μ) + Q * (∫ z, W z ∂μ) := by
  have hi := (he.const_mul P).add (hw.const_mul Q)
  have hi' := hi.mono' hf h
  refine ⟨hi', (integral_mono_ae hi'.norm hi h).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (he.const_mul P) (hw.const_mul Q), integral_const_mul, integral_const_mul]

theorem bounded_test [NormedSpace ℝ R] (f v : Ω → R) (hf : Integrable f μ)
    (hv : AEStronglyMeasurable v μ) (hu : ∀ᵐ z ∂μ, ‖v z‖ ≤ 1) :
    Integrable (fun z => v z * f z) μ ∧
    ‖∫ z, v z * f z ∂μ‖ ≤ ∫ z, ‖f z‖ ∂μ := by
  have h : ∀ᵐ z ∂μ, ‖v z * f z‖ ≤ ‖f z‖ := by
    filter_upwards [hu] with z hz
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_eq (one_mul _)
  have hi := hf.norm.mono' (hv.mul hf.aestronglyMeasurable) h
  exact ⟨hi, (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm hf.norm h)⟩

variable {I H E : Type*} [AddCommGroup E] [Module R E]

def remainder (D : Ω → Reading I R E) (S : Ω → Display I H R) (l : List I) (z : Ω) :=
  (D z).low (S z) l - (D z).full l

theorem integrated_reduction (D : Ω → Reading I R E) (S : Ω → Display I H R) (l : List I)
    {M K δ : ℝ} {e W : Ω → ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hf : AEStronglyMeasurable (remainder D S l) μ)
    (he : Integrable e μ) (hw : Integrable W μ)
    (hb : ∀ᵐ z ∂μ, 0 ≤ e z ∧ (S z).Bounds M (e z) δ ∧ (D z).envelope l K (W z)) :
    Integrable (remainder D S l) μ ∧ (∫ z, ‖remainder D S l z‖ ∂μ) ≤
      expense l.length M K * (∫ z, e z ∂μ) + small l.length δ * (∫ z, W z ∂μ) := by
  refine integrate_cost _ hf he hw ?_
  filter_upwards [hb] with z hz
  exact draw_reduction _ _ _ hM hz.1 hδ hδ' hz.2.1 hz.2.2

#print axioms XuGap.Measured.Window.integrate_cost
#print axioms XuGap.Measured.Window.bounded_test
#print axioms XuGap.Measured.Window.remainder
#print axioms XuGap.Measured.Window.integrated_reduction

end XuGap.Measured.Window
