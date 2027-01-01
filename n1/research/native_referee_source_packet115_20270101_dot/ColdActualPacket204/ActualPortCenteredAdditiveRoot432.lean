import Mathlib.Analysis.Real.Sqrt
import YM.CF.Operator.Basic
/-! Literal real additive mass μ>−1 and centered fraction r=μ/(1+μ).
The exact positive square-root scale is shared by every physical
field and the same affine quadratic; no independent mass fit. -/
namespace Paper
open YM YM.CF Matrix
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][DecidableEq n]
theorem actualPortCenteredAdditiveRoot432(mu:ℝ)(hmu: -1<mu):
    let r:ℝ:=mu/(1+mu)
    let a:ℝ:=Real.sqrt (1+mu)
    let b:ℝ:=a⁻¹
    0<a ∧ 0<b ∧ a*a*(1-r)=1 ∧ b*b=1-r ∧ a*b=1:=by
  intro r a b
  have hpos:0<1+mu:=by linarith
  have ha:0<a:=Real.sqrt_pos.2 hpos
  have hab:a*b=1:=mul_inv_cancel₀ (ne_of_gt ha)
  have hsq:a*a=1+mu:=Real.mul_self_sqrt hpos.le
  have hq:1-r=(1+mu)⁻¹:=by unfold r;field_simp [ne_of_gt hpos];ring
  refine ⟨ha,inv_pos.mpr ha,?_,?_,hab⟩
  · rw [hsq,hq,mul_inv_cancel₀ (ne_of_gt hpos)]
  · rw [hq,←hsq]
    unfold b
    field_simp [ne_of_gt ha]

theorem actualPortCenteredAdditiveQuadratic432(mu:ℝ)(hmu: -1<mu)(C D:Op n):
    let r:ℂ:=(mu/(1+mu):ℝ)
    ((1+mu:ℝ):ℂ) • ((1-r) • (C*D)+r • C)=
      C*(D+(mu:ℂ) • 1):=by
  intro r
  have hpos:0<1+mu:=by linarith
  have h0:((1+mu:ℝ):ℂ)≠0:=by exact_mod_cast (ne_of_gt hpos)
  have hr:((1+mu:ℝ):ℂ)*r=(mu:ℂ):=by
    unfold r
    rw [Complex.ofReal_div]
    field_simp
  have hq:((1+mu:ℝ):ℂ)*(1-r)=1:=by
    rw [mul_sub,mul_one,hr]
    norm_num
  rw [smul_add,smul_smul,smul_smul,hq,hr,one_smul,mul_add,mul_smul_comm,mul_one]
end
end Paper
#print axioms Paper.actualPortCenteredAdditiveRoot432
#print axioms Paper.actualPortCenteredAdditiveQuadratic432
