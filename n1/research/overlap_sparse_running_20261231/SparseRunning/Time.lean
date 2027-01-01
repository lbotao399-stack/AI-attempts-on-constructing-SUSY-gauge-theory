import SparseRunning.Mesh

/-! Turn the radial equation into a constant-coefficient equation in log radius. The log step can be selected before sampling. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {γ C h : ℝ} {F E : ℝ → V}

theorem time_change (M : V →L[ℂ] V) (p : 0 < h) {R : ℝ}
    (hR : ∀ r ∈ Ioo 0 R, ‖E r‖ ≤ C * r ^ γ ∧
      HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r)
    {t : ℝ} (k : Real.exp (h*t) < R) :
    HasDerivAt (fun s => F (Real.exp (h*s)))
      ((h • M) (F (Real.exp (h*t))) + h • E (Real.exp (h*t))) t ∧
      ‖h • E (Real.exp (h*t))‖ ≤ h * C * Real.exp ((h*γ)*t) := by
  obtain ⟨b,d⟩ := hR _ ⟨Real.exp_pos _,k⟩
  constructor
  · have v : HasDerivAt (fun s => Real.exp (h*s)) (Real.exp (h*t) * h) t := by
      simpa using ((hasDerivAt_id' t).const_mul h).exp
    refine (d.scomp t v).congr_deriv ?_
    rw [smul_smul,ContinuousLinearMap.smul_apply,← smul_add]
    congr 1
    field_simp
  · rw [norm_smul,Real.norm_of_nonneg p.le, mul_assoc, mul_assoc, show h * (γ*t) = (h*t)*γ by ring,
      Real.exp_mul (h*t) γ]
    exact mul_le_mul_of_nonneg_left b p.le

end SparseRunning

#print axioms SparseRunning.time_change
