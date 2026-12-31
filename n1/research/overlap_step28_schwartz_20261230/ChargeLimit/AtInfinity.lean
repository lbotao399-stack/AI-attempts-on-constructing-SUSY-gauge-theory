import ChargeLimit.Quadratic
import ChargeLimit.Escape

/-! Along an unbounded fit, normalize the coefficients and send the
right side to zero. Each individual residual has degree one or two. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit
namespace Monomials
open Physical

lemma encode_continuous : Continuous (fun p : Fit × ℂ => encode (p.1 0) (p.1 1) (p.1 2) p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [encode] <;> fun_prop

variable {P : ℂ → ℂ → ℂ → ℂ → ℂ}

lemma Row.continuous (h : Row P) :
    Continuous (fun p : Fit × ℂ => P (p.1 0) (p.1 1) (p.1 2) p.2) := by
  obtain ⟨L,hL⟩ := h.linear
  simp only [hL]
  exact L.continuous_of_finiteDimensional.comp encode_continuous

lemma Row.at_one (h : Row P) : Continuous (fun x : Fit => P (x 0) (x 1) (x 2) 1) :=
  h.continuous.comp (continuous_id.prodMk (continuous_const (y:=(1:ℂ))))

lemma Row.at_zero (h : Row P) {x : ℕ → Fit} {u : Fit}
    (he : Tendsto (fun n => P (x n 0) (x n 1) (x n 2) 1) atTop (𝓝 0))
    (hx : Tendsto (fun n => ‖x n‖) atTop atTop)
    (hu : Tendsto (Escape.unit ∘ x) atTop (𝓝 u)) : P (u 0) (u 1) (u 2) 0 = 0 := by
  have hs : Tendsto (fun n => (Escape.scale (x n) : ℂ)) atTop (𝓝 0) :=
    by simpa only [Complex.ofReal_zero,Function.comp_def,Escape.scale] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hx)
  have ht : Tendsto (fun n => (Escape.scale (x n):ℂ)^2 * 1) atTop (𝓝 0) := by
    simpa using (hs.pow 2).mul_const 1
  have hl := h.continuous.continuousAt.tendsto.comp (hu.prodMk_nhds ht)
  obtain ⟨d,hd⟩ := h.scale
  apply tendsto_nhds_unique hl
  simp only [Function.comp_def,Escape.unit,Pi.smul_apply,Complex.real_smul,hd]
  simpa only [mul_zero] using (hs.pow d).mul he

end Monomials

namespace Physical.Cells
variable {T : QuantumTheory} {V : Kinematics T}

theorem trace_at_zero {x : ℕ → Fit} {u : Fit}
    (he : Tendsto (costTrace V ∘ x) atTop (𝓝 0))
    (hx : Tendsto (fun n => ‖x n‖) atTop atTop)
    (hu : Tendsto (Escape.unit ∘ x) atTop (𝓝 u)) : costTrace V u = 0 := by
  have hs : Tendsto (Escape.scale ∘ x) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  apply tendsto_nhds_unique ((trace_continuous V).continuousAt.tendsto.comp hu)
  have hz (y : Fit) : Escape.unit y = (Escape.scale y : ℂ) • y := by
    ext i
    simp [Escape.unit,Complex.real_smul]
  simp only [Function.comp_def,hz,trace_smul,Complex.norm_real]
  simpa only [Function.comp_def,mul_zero] using (hs.norm.pow 2).mul he

end Physical.Cells
end ChargeLimit
