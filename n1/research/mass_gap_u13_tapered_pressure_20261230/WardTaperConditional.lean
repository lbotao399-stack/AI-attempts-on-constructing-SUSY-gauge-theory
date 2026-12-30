import XuGap.WardTaperEntropy

/-!
# Conditional relative entropy with the unchanged exterior
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p q r K : X → ℝ} {M : ℝ}

theorem conditional_entropy (mp : Measurable p) (mr : Measurable r)
    (ip : Integrable p μ) (ir : Integrable r μ)
    (ik : Integrable (fun x => K x*p x) μ)
    (ic : Integrable (fun x => p x*(q x/r x)) μ)
    (hp : ∫ x, p x ∂μ = 1) (hr : ∫ x, r x ∂μ = 1)
    (hc : ∫ x, p x*(q x/r x) ∂μ ≤ 1)
    (he : ∀ᵐ x ∂μ, 0 ≤ p x ∧ 0 ≤ r x ∧ (0 < p x → 0 < r x) ∧
      p x ≤ Real.exp (M+K x)*q x) :
    Integrable (fun x => p x*Real.log (p x/r x)) μ ∧
    0 ≤ ∫ x, p x*Real.log (p x/r x) ∂μ ∧
    ∫ x, p x*Real.log (p x/r x) ∂μ ≤ M + ∫ x, K x*p x ∂μ := by
  have hl : ∀ᵐ x ∂μ, p x-r x ≤ p x*Real.log (p x/r x) :=
    he.mono fun _ h => log_floor h.1 h.2.1 h.2.2.1
  have hu : ∀ᵐ x ∂μ, p x*Real.log (p x/r x) ≤
      K x*p x+(M-1)*p x+p x*(q x/r x) :=
    he.mono fun _ h => log_ceiling h.1 h.2.2.1 h.2.2.2
  have il : Integrable (fun x => p x-r x) μ := ip.sub ir
  have im : Integrable (fun x => (M-1)*p x) μ := ip.const_mul _
  have ia : Integrable (fun x => K x*p x+(M-1)*p x) μ := ik.add im
  have iu : Integrable (fun x => K x*p x+(M-1)*p x+p x*(q x/r x)) μ := ia.add ic
  have it := integrable_of_le_of_le (mp.mul (mp.div mr).log).aestronglyMeasurable hl hu il iu
  refine ⟨it,?_,?_⟩
  · have h := integral_mono_ae il it hl
    rw [integral_sub ip ir,hp,hr,sub_self] at h
    exact h
  · have h := integral_mono_ae it iu hu
    rw [integral_add ia ic,integral_add ik im,integral_const_mul,hp,mul_one] at h
    linarith only [h,hc]

#print axioms XuGap.WardTaper.conditional_entropy

end XuGap.WardTaper
