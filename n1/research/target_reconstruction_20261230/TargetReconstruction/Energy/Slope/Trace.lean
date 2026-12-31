import TargetReconstruction.Energy.Slope.Residues
import TargetReconstruction.Energy.Slope.Smooth

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Trace.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The physical scale cancels in the bare poles. On the base the
real part of the actual logarithmic derivative is preserved exactly. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

variable {l r h t V B : ℝ} {f : ℂ → ℂ} {E : Envelope l r h t V B f}

theorem chart_regular (E : Envelope l r h t V B f) {x : ℝ} (hx : x ∈ Icc l r) :
    DifferentiableAt ℂ f x := by
  have a := E.unit.1.differentiableAt (isOpen_ball.mem_nhds (base_in E hx))
  have e : f = (f ∘ back E.y t) ∘ chart E.y t := by
    ext w
    simp [chart_back E.ht]
  exact e.symm ▸ a.comp (x : ℂ) (chart_diff E.y t x)

theorem trace_physical (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) :
    logDeriv f x / (V : ℂ) = ((∑ i, ((x : ℂ) - pole d i)⁻¹) / (V : ℂ)) + smooth d x := by
  have dn : (f ∘ back E.y t) (chart E.y t x) ≠ 0 := by
    rw [Function.comp_apply, chart_back E.ht]
    exact E.nz x hx
  have a := split_log d.product d.disk (E.range _ (bottom_mem hx E.hh))
    (d.schur.1.differentiableAt (isOpen_ball.mem_nhds (base_in E hx))) dn
  have df : DifferentiableAt ℂ f (back E.y t (chart E.y t x)) := by
    rw [chart_back E.ht]
    exact chart_regular E hx
  have db : HasDerivAt (back E.y t) (t : ℂ) (chart E.y t x) := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_id' (chart E.y t x)).const_mul (t : ℂ)).const_add
      (E.y : ℂ)) (mul_one _)
  rw [logDeriv_comp df db.differentiableAt, db.deriv, chart_back E.ht] at a
  have k (i : Fin d.q) :
      (chart E.y t x - d.a i)⁻¹ = ((x : ℂ) - pole d i)⁻¹ * (t : ℂ) := by
    rw [chart_sub _ E.ht, inv_div, pole, div_eq_mul_inv, mul_comm]
  simp only [k, ← Finset.sum_mul] at a
  have n : (t : ℂ) ≠ 0 := by exact_mod_cast E.ht.ne'
  rw [← mul_div_cancel_right₀ (logDeriv f x) n, a, add_div, mul_div_cancel_right₀ _ n, smooth]
  ring

theorem trace_real (d : Record E) {x : ℝ} (hx : x ∈ Icc l r) :
    (residues d x + smooth d x).re = (logDeriv f x).re / V := by
  rw [Complex.add_re, residues_re, ← Complex.div_ofReal_re, trace_physical d hx,
    Complex.add_re]

theorem log_base (E : Envelope l r h t V B f) {x : ℝ} (hx : x ∈ Icc l r)
    (pos : 0 < (f x).re) :
    HasDerivAt (fun w : ℝ => Real.log ‖f w‖ / V) ((logDeriv f x).re / V) x := by
  have a := (chart_regular E hx).hasDerivAt.clog (Complex.mem_slitPlane_iff.mpr (.inl pos))
  simpa only [Complex.log_re, logDeriv_apply] using a.real_of_complex.div_const V

end SlopeSelection
