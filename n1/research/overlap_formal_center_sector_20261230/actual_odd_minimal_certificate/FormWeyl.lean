import FormPlane
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

def phaseZ : ℂ := -(formTan:ℂ) * Complex.I
def phaseQ : ℂ := Complex.exp (-(formTheta:ℂ)*Complex.I)

theorem phase_tangent : phaseQ - 1 = phaseZ * (phaseQ + 1) := by
  let x := formTheta/2
  have pos : 0 < Real.cos x := by unfold x; linarith [form_half_cos]
  have nz : (Real.cos x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have e : phaseQ * Complex.exp ((x:ℂ)*Complex.I) =
      Complex.exp ((-(x:ℂ))*Complex.I) := by
    rw [phaseQ,← Complex.exp_add]
    congr 1
    unfold x
    push_cast
    ring
  apply mul_right_cancel₀ (Complex.exp_ne_zero ((x:ℂ)*Complex.I))
  rw [sub_mul,e,one_mul,mul_assoc,add_mul,e,one_mul,Complex.exp_mul_I,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin]
  change _ = (-((Real.sin x / Real.cos x:ℝ):ℂ)*Complex.I) * _
  rw [Complex.ofReal_div]
  field_simp
  ring

theorem phase_center : phaseQ + star phaseQ = (2:ℂ) * Real.cos formTheta := by
  rw [phaseQ,Complex.star_def,← Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_mul_neg,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
  ring

def ruleW (U V : Op I) (z : ℂ) : Prop := U*V - V*U = z • (U*V + V*U)

omit [DecidableEq I] in
theorem ruleW_swap (U V : Op I) (z : ℂ) (h : ruleW U V z) : ruleW V U (-z) := by
  rw [ruleW,← neg_sub,show U*V - V*U = _ from h,add_comm,neg_smul]

theorem ruleW_adj (U V : Op I) (z : ℂ) (hu : U ∈ unitary (Op I))
    (h : ruleW U V z) : ruleW (star U) V (-z) := by
  unfold ruleW at *
  have t := congrArg (fun X => star U * X * star U) h
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_sub,mul_add,sub_mul,add_mul,
    ← mul_assoc,hu.1,one_mul] at t
  rw [mul_assoc (star U * V),hu.2,mul_one] at t
  rw [← neg_sub,t,add_comm,neg_smul]

theorem ruleW_data (U V : Op I) (hu : U ∈ unitary (Op I)) (hv : V ∈ unitary (Op I))
    (hw : U*V = phaseQ • (V*U)) :
    ruleW U V phaseZ ∧ ruleW U (star V) (-phaseZ) ∧ ruleW (star U) V (-phaseZ) ∧
      ruleW (star U) (star V) phaseZ := by
  have h : ruleW U V phaseZ := by
    rw [ruleW,hw,show phaseQ • (V*U) - V*U = (phaseQ-1) • (V*U) by rw [sub_smul,one_smul],
      phase_tangent,mul_smul,add_smul,one_smul]
  have s := ruleW_swap _ _ _ (ruleW_adj _ _ _ hv (ruleW_swap _ _ _ h))
  rw [neg_neg] at s
  refine ⟨h,s,ruleW_adj _ _ _ hu h,?_⟩
  simpa only [neg_neg] using ruleW_adj _ _ _ hu s

theorem spin_rules (W : WilsonFrame I) (i j : Axis)
    (hw : W.T i * W.T j = phaseQ • (W.T j * W.T i)) :
    let C := fun k => 1-W.lap k
    let D := W.diff
    (D i * C j - C j * D i = phaseZ • (C i * D j + D j * C i)) ∧
    (C i * D j - D j * C i = phaseZ • (D i * C j + C j * D i)) ∧
    (D i * D j - D j * D i = phaseZ • (C i * C j + C j * C i)) := by
  obtain ⟨h,k,m,n⟩ := ruleW_data _ _ (W.shiftU i) (W.shiftU j) hw
  unfold ruleW at h k m n
  dsimp only
  simp only [WilsonFrame.diff,WilsonFrame.lap,sub_sub_cancel,← Complex.coe_smul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Matrix.mul_smul,Matrix.smul_mul,
    add_mul,sub_mul,mul_sub,mul_add]
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := module) (1/4:ℂ) • h + (1/4:ℂ) • k - (1/4:ℂ) • m - (1/4:ℂ) • n
  · linear_combination (norm := module) (1/4:ℂ) • h - (1/4:ℂ) • k + (1/4:ℂ) • m - (1/4:ℂ) • n
  · linear_combination (norm := module) (1/4:ℂ) • h - (1/4:ℂ) • k - (1/4:ℂ) • m + (1/4:ℂ) • n

theorem phase_unit : star phaseQ * phaseQ = 1 := by
  simp [phaseQ,← Complex.exp_conj,← Complex.exp_add]

theorem shifted_cos (U V : Op I) (hu : U ∈ unitary (Op I))
    (hw : U*V = phaseQ • (V*U)) :
    star U * hermPart V * U + U * hermPart V * star U =
    (2*Real.cos formTheta:ℝ) • hermPart V := by
  have l : U*V*star U = phaseQ • V := by
    rw [hw,Matrix.smul_mul,mul_assoc,hu.2,mul_one]
  have r : star U * V * U = star phaseQ • V := by
    have h : V = phaseQ • (star U * V * U) := by
      rw [mul_assoc,← Matrix.mul_smul,← hw,← mul_assoc,hu.1,one_mul]
    conv_rhs => rw [h,smul_smul,phase_unit,one_smul]
  have e : star U * V * U + U * V * star U = (2*Real.cos formTheta:ℝ) • V := by
    rw [r,l,← add_smul,add_comm,phase_center,← Complex.coe_smul,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have p := congrArg star e
  simp only [star_add,star_mul,star_star,star_smul,star_trivial (2*Real.cos formTheta:ℝ),
    ← mul_assoc] at p
  simp only [hermPart,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,smul_add]
  rw [smul_comm (2*Real.cos formTheta:ℝ) (1/2:ℝ),
      smul_comm (2*Real.cos formTheta:ℝ) (1/2:ℝ) (star V),← e,← p]
  module

#print axioms phase_tangent
#print axioms phase_center
#print axioms ruleW_swap
#print axioms ruleW_adj
#print axioms ruleW_data
#print axioms spin_rules
#print axioms phase_unit
#print axioms shifted_cos
end Actual1655.EvenFlux
