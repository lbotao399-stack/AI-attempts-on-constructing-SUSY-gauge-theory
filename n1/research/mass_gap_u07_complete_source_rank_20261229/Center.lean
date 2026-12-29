import VacuumRank.FiniteLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Interlaced four-slot readings compared to the original vacuum
mean. The numerical terms cancel before absolute values are used. -/

namespace VacuumRank

open MeasureTheory
open scoped ComplexConjugate

noncomputable def center (W μ τ : ℂ) (a : ℝ) : ℝ :=
  W.re - 2 * (τ * conj μ).re + a * ‖μ‖^2

/-- Only the two uncrossed products involve the full mean. -/
theorem cancel_products (W μ F R : ℂ) (a : ℝ) :
    center (a*W + μ * conj R + R * conj μ + F) μ (a*μ + R) a =
      a * center W μ μ 1 + F.re := by
  unfold center
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  ring

theorem center_price (w s μ : ℂ) :
    ‖s-μ‖^2 ≤ center w μ s 1 + ‖s * conj s - w‖ := by
  unfold center
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm (s * conj s - w))
  rw [Complex.sub_re, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]

theorem center_integrable {w s : Ω → ℂ} (μ : ℂ)
    (hw : Integrable w ν) (hs : Integrable s ν) :
    Integrable (fun x => center (w x) μ (s x) 1) ν := by
  have h1 : Integrable (fun x => (w x).re) ν := hw.re
  have h2 : Integrable (fun x => (s x * conj μ).re) ν := (hs.mul_const (conj μ)).re
  exact (h1.sub (h2.const_mul 2)).add (integrable_const _)

theorem center_integral {w s : Ω → ℂ} (μ : ℂ)
    (hw : Integrable w ν) (hs : Integrable s ν) :
    (∫ x, center (w x) μ (s x) 1 ∂ν) =
      center (∫ x, w x ∂ν) μ (∫ x, s x ∂ν) (ν.real Set.univ) := by
  have h1 : Integrable (fun x => (w x).re) ν := hw.re
  have h2 : Integrable (fun x => (s x * conj μ).re) ν := (hs.mul_const (conj μ)).re
  have h3 : (∫ x, (w x).re ∂ν) = (∫ x, w x ∂ν).re := integral_re hw
  have h4 : (∫ x, (s x * conj μ).re ∂ν) = ((∫ x, s x ∂ν) * conj μ).re := by
    rw [← integral_mul_const]
    exact integral_re (hs.mul_const _)
  have h5 : Integrable (fun x => (w x).re - 2*(s x * conj μ).re) ν :=
    h1.sub (h2.const_mul 2)
  unfold center
  rw [integral_add h5 (integrable_const _), integral_sub h1 (h2.const_mul 2),
    integral_const_mul, h3, h4, integral_const, smul_eq_mul, one_mul]

theorem variance_paid {w s : Ω → ℂ} (μ : ℂ) {b : Ω → ℝ}
    (hw : Integrable w ν) (hs : Integrable s ν)
    (hv : Integrable (fun x => ‖s x - μ‖^2) ν)
    (hb : Integrable b ν)
    (h : ∀ᵐ x ∂ν, ‖s x * conj (s x) - w x‖ ≤ b x) :
    (∫ x, ‖s x - μ‖^2 ∂ν) ≤
      center (∫ x, w x ∂ν) μ (∫ x, s x ∂ν) (ν.real Set.univ) + (∫ x, b x ∂ν) := by
  rw [← center_integral μ hw hs, ← integral_add (center_integrable μ hw hs) hb]
  refine integral_mono_ae hv ((center_integrable μ hw hs).add hb) ?_
  filter_upwards [h] with x hx
  exact (center_price (w x) (s x) μ).trans (add_le_add le_rfl hx)

end VacuumRank

#print axioms VacuumRank.center
#print axioms VacuumRank.cancel_products
#print axioms VacuumRank.center_price
#print axioms VacuumRank.center_integrable
#print axioms VacuumRank.center_integral
#print axioms VacuumRank.variance_paid
