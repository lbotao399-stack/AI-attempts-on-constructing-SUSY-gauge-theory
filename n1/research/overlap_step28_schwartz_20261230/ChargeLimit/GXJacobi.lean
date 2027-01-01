import ChargeLimit.GXProduct
import ChargeLimit.GDRatio

/-! Jacobi's mixed formula for a general background-dependent complex matrix with real amplitude parameters. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
  {f : ℝ → ℝ → Mat I I} {D A B C F : Mat I I}

def priceOf (f : ℝ → ℝ → Mat I I) (x y : ℝ) :=
  Real.log ‖(f x y).det / (f 0 0).det‖

lemma Data2.normal (hf : Data2 f 1 A B C) : Mixed (priceOf f) (C - A * B).trace.re := by
  have hv : ∀ᶠ x in 𝓝 0, (f x 0).det ∈ Complex.slitPlane :=
    (Screening.det_deriv hf.first).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp [hf.value]))
  have hi : ∀ᶠ x in 𝓝 0, HasDerivAt (priceOf f x)
      ((f x 0)⁻¹ * deriv (f x) 0).trace.re 0 := by
    filter_upwards [hv,hf.near] with x hx hy
    unfold priceOf
    simp only [hf.value,det_one,div_one,← Complex.log_re]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (Screening.log_deriv hy.hasDerivAt hx)
  have hu := Screening.inv_deriv hf.first (by simp [hf.value])
  have hh := Screening.tr_deriv (hu.fun_mul hf.cross)
  simp [hf.second.deriv,hf.value,neg_add_eq_sub] at hh
  rw [← Matrix.trace_sub] at hh
  refine ⟨hi.mono (fun _ h => h.differentiableAt),?_⟩
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh).congr_of_eventuallyEq
    (hi.mono fun _ hx => hx.deriv)

theorem nonlinear (hf : Data2 f D A B C) (h : F * D = 1) :
    Mixed (priceOf f) (F*C - F*A*(F*B)).trace.re := by
  have ht : Data2 (fun x y => F * f x y) (F*D) (F*A) (F*B) (F*C) := by
    simpa only [zero_mul,zero_add] using (Data2.const F).times hf
  rw [h] at ht
  have hv : F.det = D.det⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← det_mul,h,det_one])
  have he : priceOf f = priceOf (fun x y => F * f x y) := by
    funext x y
    simp only [priceOf,hf.value,h,det_one,div_one]
    rw [det_mul,hv,div_eq_mul_inv,mul_comm]
  rw [he]
  exact ht.normal

end ChargeLimit.VectorLoop.FiniteDet
