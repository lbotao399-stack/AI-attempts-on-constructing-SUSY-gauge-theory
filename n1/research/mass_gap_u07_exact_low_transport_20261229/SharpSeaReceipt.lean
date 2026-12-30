import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# A measurable majorant for adaptive bounded readings

This formulation also prices pointwise suprema over masks. The
actual test only needs measurability when its integral is taken.
-/

noncomputable section
open MeasureTheory
namespace XuGap.SharpLow

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω)

def Paid (f : Ω → ℝ) (B : ℝ) : Prop :=
  ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ᵐ ω ∂μ, f ω ≤ g ω) ∧ (∫ ω, g ω ∂μ) ≤ B

theorem pay_sum (f : Ω → ℝ) (g : J → Ω → ℝ) {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U)
    (B : J → ℝ)
    (h : ∀ j, Integrable (g j) μ ∧ (∫ ω, g j ω ∂μ) ≤ B j)
    (hd : ∀ᵐ ω ∂μ, f ω ≤ L * ((∑ j, g j ω)*U)) :
    Paid μ f (L*((∑ j, B j)*U)) := by
  have hi : Integrable (fun ω => ∑ j, g j ω) μ :=
    integrable_finset_sum _ fun j _ => (h j).1
  refine ⟨_,(hi.mul_const U).const_mul L,hd,?_⟩
  rw [integral_const_mul,integral_mul_const,
    integral_finset_sum _ (fun j _ => (h j).1)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => (h j).2) hU) hL

variable {μ} {f : Ω → ℝ} {B : ℝ}

theorem Paid.read (h : Paid μ f B) (hf : AEMeasurable f μ) (hn : ∀ ω, 0 ≤ f ω) :
    Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ B := by
  obtain ⟨g,hi,he,hb⟩ := h
  have hu := hi.mono' hf.aestronglyMeasurable (he.mono fun ω hw => by
    rw [Real.norm_of_nonneg (hn ω)]
    exact hw)
  exact ⟨hu,(integral_mono_ae hu hi he).trans hb⟩

theorem Paid.signed (h : Paid μ f B) {z : Ω → ℂ} (hz : AEMeasurable z μ)
    (hn : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ f ω) :
    Integrable z μ ∧ ‖∫ ω, z ω ∂μ‖ ≤ B := by
  obtain ⟨g,hi,he,hb⟩ := h
  have hd : ∀ᵐ ω ∂μ, ‖z ω‖ ≤ g ω := hn.and he |>.mono fun _ hw => hw.1.trans hw.2
  have hu := hi.mono' hz.aestronglyMeasurable hd
  exact ⟨hu,(norm_integral_le_integral_norm _).trans ((integral_mono_ae hu.norm hi hd).trans hb)⟩

#print axioms XuGap.SharpLow.Paid
#print axioms XuGap.SharpLow.pay_sum
#print axioms XuGap.SharpLow.Paid.read
#print axioms XuGap.SharpLow.Paid.signed

end XuGap.SharpLow
