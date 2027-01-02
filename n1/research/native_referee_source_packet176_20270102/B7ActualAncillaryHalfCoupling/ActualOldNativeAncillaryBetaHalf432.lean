import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section
/-- The original real trial reference y and its actual narrow complex disk.
External β does not change the held chart g=(sqrt y)⁻¹. -/
theorem actualOldNativeAncillaryBetaHalf432(β:ℂ)(y c ell:ℝ)(hy:0<y)(hell:0<ell)
    (hdel:12≤ell^30)(hc:3*y/4≤c)(hdisk:‖β-(c:ℂ)‖≤3*y/ell^30):
    0≤β.re ∧ (1/2:ℝ)≤β.re*((Real.sqrt y)⁻¹)^2:=by
  have hp:0<ell^30:=pow_pos hell _
  have hd:3*y/ell^30≤y/4:=by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_left hdel hy.le]
  have hre:|β.re-c|≤3*y/ell^30:=by
    simpa using (Complex.abs_re_le_norm (β-(c:ℂ))).trans hdisk
  have hr:y/2≤β.re:=by linarith [(abs_le.mp hre).1]
  refine ⟨by linarith,?_⟩
  rw [inv_pow,Real.sq_sqrt hy.le]
  rw [←div_eq_mul_inv]
  exact (le_div_iff₀ hy).2 (by linarith)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAncillaryBetaHalf432
