import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Uniform local Taylor control on the fixed rescaled annulus.
This is the analytic estimate needed by a single curvature
contraction in the localized free current flux. No long-distance
field estimate or coincidence extension is used. -/
namespace ActualRadialTaylorLite432
open MeasureTheory Set Metric Filter Asymptotics
noncomputable section
abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem local_taylor_uniform
    {f:E4→ℂ} {x:E4} {D:E4→L[ℝ]ℂ} (hf:HasFDerivAt f D x)
    (R ε : ℝ) (hR : 0<R) (hε : 0<ε) :
    ∃ δ>0,∀ r,0<r→r<δ→∀ u:E4,‖u‖≤R →
      ‖(f (x+r•u)-f x)/(r:ℂ)-D u‖≤ε*R := by
  have h := (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)) hε
  obtain ⟨d,hd,hdest⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨d/(R+1),by positivity,?_⟩
  intro r hr hrδ u hu
  have hm : ‖r•u‖<d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have ht : r*(R+1)<d := (lt_div_iff₀ (by positivity : 0<R+1)).mp hrδ
    calc
      _ ≤ r*R := mul_le_mul_of_nonneg_left hu hr.le
      _ < d := by linarith
  have hb := hdest (mem_ball_zero_iff.mpr hm)
  have he : (f (x+r•u)-f x)/(r:ℂ)-D u =
      (f (x+r•u)-f x-D (r•u))/(r:ℂ) := by
    rw [map_smul,Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    ring
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  apply (div_le_iff₀ hr).2
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hb
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hu hr.le])

/-- Integrate the literal uniform bound against an integrable
fixed angular/radial coefficient supported inside radius R.
Outside its support the product is identically zero. -/
theorem weighted_taylor_error
    {f:E4→ℂ} {x:E4} {D:E4→L[ℝ]ℂ} (hf:HasFDerivAt f D x)
    (K:E4→ℂ) (hK:Integrable K) (R ε:ℝ) (hR:0<R) (hε:0<ε)
    (hs:∀ u:E4, K u≠0→‖u‖≤R) :
    ∃ δ>0,∀ r,0<r→r<δ→
      ‖∫ u:E4,K u*((f (x+r•u)-f x)/(r:ℂ)-D u)‖ ≤
        ε*R*(∫ u:E4,‖K u‖) := by
  obtain ⟨δ,hδ,H⟩ := local_taylor_uniform hf R ε hR hε
  refine ⟨δ,hδ,?_⟩
  intro r hr hrs
  have hi : Integrable (fun u:E4=>ε*R*‖K u‖) := hK.norm.const_mul (ε*R)
  have hb : ∀ᵐ u:E4,‖K u*((f (x+r•u)-f x)/(r:ℂ)-D u)‖≤ε*R*‖K u‖ := by
    filter_upwards [] with u
    by_cases hu:K u=0
    · simp [hu]
    rw [norm_mul,mul_comm (ε*R)]
    exact mul_le_mul_of_nonneg_left (H r hr hrs u (hs u hu)) (norm_nonneg _)
  calc
    _ ≤ ∫ u:E4,ε*R*‖K u‖ := norm_integral_le_of_norm_le hi hb
    _ = _ := by rw [integral_const_mul]

end
end ActualRadialTaylorLite432

#print axioms ActualRadialTaylorLite432.local_taylor_uniform
#print axioms ActualRadialTaylorLite432.weighted_taylor_error
