import FormProduct
import UniformConstants

/-! Signed Weyl correction with a variable positive angle.
Use the phase-independent spin product and Hermitian identities from FormProduct. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

variable (θ : ℝ)
def thetaZ : ℂ := -(thetaTan θ:ℂ) * Complex.I

theorem theta_center : (thetaQ θ) + star (thetaQ θ) = (2:ℂ) * Real.cos θ := by
  rw [thetaQ,Complex.star_def,← Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_mul_neg,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
  ring

theorem theta_shifted_cos (U V : Op I) (hu : U ∈ unitary (Op I))
    (hw : U*V = thetaQ θ • (V*U)) :
    star U * hermPart V * U + U * hermPart V * star U =
    (2*Real.cos θ:ℝ) • hermPart V := by
  have l : U*V*star U = thetaQ θ • V := by
    rw [hw,Matrix.smul_mul,mul_assoc,hu.2,mul_one]
  have r : star U * V * U = star (thetaQ θ) • V := by
    have h : V = thetaQ θ • (star U * V * U) := by
      rw [mul_assoc,← Matrix.mul_smul,← hw,← mul_assoc,hu.1,one_mul]
    conv_rhs => rw [h,smul_smul,theta_unit,one_smul]
  have e : star U * V * U + U * V * star U = (2*Real.cos θ:ℝ) • V := by
    rw [r,l,← add_smul,add_comm,theta_center,← Complex.coe_smul,Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have p := congrArg star e
  simp only [star_add,star_mul,star_star,star_smul,star_trivial (2*Real.cos θ:ℝ),
    ← mul_assoc] at p
  simp only [hermPart,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,smul_add]
  rw [smul_comm (2*Real.cos θ:ℝ) (1/2:ℝ),
      smul_comm (2*Real.cos θ:ℝ) (1/2:ℝ) (star V),← e,← p]
  module

/-- Two conjugate squares bound the Laplacian anticommutator at quadratic cost. -/
theorem theta_anticom_lower (W : WilsonFrame I) (i j : Axis)
    (hw : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    -((1-Real.cos θ) • (1:Op I)) ≤ W.lap i * W.lap j + W.lap j * W.lap i := by
  let U := W.T i
  let M := W.lap j
  let eps := 1-Real.cos θ
  have hu : U ∈ unitary (Op I) := W.shiftU i
  have hm : 0 ≤ M := W.lap_nonneg j
  have conj : star U * M * U + U * M * star U =
      (2:ℝ) • M + (2*eps) • (1-M) := by
    have em : M = 1-hermPart (W.T j) := rfl
    rw [em,mul_sub,mul_one,sub_mul,hu.1,mul_sub,mul_one,sub_mul,hu.2]
    have rel := theta_shifted_cos θ U (W.T j) hu hw
    unfold eps
    linear_combination (norm := module) -rel
  have pos := add_nonneg (star_left_conjugate_nonneg hm (U-1))
    (star_left_conjugate_nonneg hm (star U-1))
  have e : star (U-1) * M * (U-1) + star (star U-1) * M * (star U-1) =
      (2:ℝ) • (W.lap i * M + M * W.lap i + eps • (1-M)) := by
    rw [show W.lap i = 1-(1/2:ℝ) • (U+star U) from rfl]
    simp only [star_sub,star_one,star_star,sub_mul,mul_sub,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add]
    linear_combination (norm := module) conj
  rw [e] at pos
  have p := smul_nonneg (β:=Op I) (by norm_num : (0:ℝ) ≤ 1/2) pos
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at p
  have ep : 0 ≤ eps := sub_nonneg.mpr (Real.cos_le_one _)
  apply sub_nonneg.mp
  refine (add_nonneg p (smul_nonneg ep hm)).trans_eq ?_
  change _ = W.lap i * M + M * W.lap i - -(eps • (1:Op I))
  module

omit [Fintype I] [DecidableEq I] in
theorem thetaZ_smul (X : Op I) :
    -(thetaZ θ • X) = thetaTan θ • (Complex.I • X) := by
  rw [thetaZ,neg_mul,neg_smul,neg_neg,mul_smul,Complex.coe_smul]

omit [Fintype I] [DecidableEq I] in
theorem ithetaZ_smul (X : Op I) : Complex.I • (thetaZ θ • X) = thetaTan θ • X := by
  rw [smul_smul,thetaZ,mul_left_comm,Complex.I_mul_I,neg_mul_neg,mul_one,Complex.coe_smul]

omit [Fintype I] [DecidableEq I] in
theorem theta_scale (X Y : Op I) :
    thetaTan θ • X = thetaA θ • ((1/2:ℝ) • (X - thetaTan θ • Y)) +
       (thetaA θ * thetaTan θ) • ((1/2:ℝ) • Y) := by
  unfold thetaA
  module

variable (hp : 0 < θ) (hu : θ ≤ 16/1000)
include hp hu

theorem theta_tangent : (thetaQ θ) - 1 = (thetaZ θ) * ((thetaQ θ) + 1) := by
  let x := θ/2
  have pos : 0 < Real.cos x := by unfold x; linarith [theta_half_cos θ hp hu]
  have nz : (Real.cos x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have e : (thetaQ θ) * Complex.exp ((x:ℂ)*Complex.I) =
      Complex.exp ((-(x:ℂ))*Complex.I) := by
    rw [thetaQ,← Complex.exp_add]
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

theorem theta_ruleW (U V : Op I) (huU : U ∈ unitary (Op I)) (hv : V ∈ unitary (Op I))
    (hw : U*V = thetaQ θ • (V*U)) :
    ruleW U V (thetaZ θ) ∧ ruleW U (star V) (-(thetaZ θ)) ∧ ruleW (star U) V (-(thetaZ θ)) ∧
      ruleW (star U) (star V) (thetaZ θ) := by
  have h : ruleW U V (thetaZ θ) := by
    rw [ruleW,hw,show thetaQ θ • (V*U) - V*U = ((thetaQ θ)-1) • (V*U) by rw [sub_smul,one_smul],
      theta_tangent θ hp hu,mul_smul,add_smul,one_smul]
  have s := ruleW_swap _ _ _ (ruleW_adj _ _ _ hv (ruleW_swap _ _ _ h))
  rw [neg_neg] at s
  refine ⟨h,s,ruleW_adj _ _ _ huU h,?_⟩
  simpa only [neg_neg] using ruleW_adj _ _ _ huU s

theorem theta_spin_rules (W : WilsonFrame I) (i j : Axis)
    (hw : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    let C := fun k => 1-W.lap k
    let D := W.diff
    (D i * C j - C j * D i = thetaZ θ • (C i * D j + D j * C i)) ∧
    (C i * D j - D j * C i = thetaZ θ • (D i * C j + C j * D i)) ∧
    (D i * D j - D j * D i = thetaZ θ • (C i * C j + C j * C i)) := by
  obtain ⟨h,k,m,n⟩ := theta_ruleW θ hp hu _ _ (W.shiftU i) (W.shiftU j) hw
  unfold ruleW at h k m n
  dsimp only
  simp only [WilsonFrame.diff,WilsonFrame.lap,sub_sub_cancel,← Complex.coe_smul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Matrix.mul_smul,Matrix.smul_mul,
    add_mul,sub_mul,mul_sub,mul_add]
  refine ⟨?_,?_,?_⟩
  · linear_combination (norm := module) (1/4:ℂ) • h + (1/4:ℂ) • k - (1/4:ℂ) • m - (1/4:ℂ) • n
  · linear_combination (norm := module) (1/4:ℂ) • h - (1/4:ℂ) • k + (1/4:ℂ) • m - (1/4:ℂ) • n
  · linear_combination (norm := module) (1/4:ℂ) • h - (1/4:ℂ) • k - (1/4:ℂ) • m + (1/4:ℂ) • n

theorem theta_lower (L B C : Op I)
    (low : -((1-Real.cos θ) • (1:Op I)) ≤ L) (cap : -(1:Op I) ≤ C) :
    thetaA θ • (1+B) - (thetaB θ / 2) • (1:Op I) ≤
      L + (thetaA θ • B + (thetaA θ * thetaTan θ) • C) := by
  have a : 0 ≤ (thetaA θ) := by linarith [(thetaA_bounds θ hp hu).1]
  have t : 0 ≤ (thetaTan θ) := by unfold thetaA at a; linarith
  have u := smul_le_smul_of_nonneg_left cap (mul_nonneg a t)
  refine le_trans ?_ (add_le_add low (add_le_add le_rfl u))
  exact le_of_eq (by unfold thetaB; module)

variable (W : WilsonFrame I) (i j : Axis)

/-- The sign of the Weyl phase fixes the sign of the spin term. -/
theorem theta_identity (ne : i ≠ j)
    (hw : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    star (W.inc i) * W.inc j + star (W.inc j) * W.inc i =
      W.lap i * W.lap j + W.lap j * W.lap i +
        (thetaA θ • hermPart (topU W i * planeJ W i j * topV W j) +
         (thetaA θ * thetaTan θ) • hermPart (planeC W i * planeC W j)) := by
  have rules := theta_spin_rules θ hp hu W i j hw
  dsimp only at rules
  unfold planeC
  obtain ⟨p,q,r⟩ := rules
  rw [spin_terms W i j ne,spin_hermitian W i j ne]
  unfold planeC
  apply congrArg (fun X => W.lap i * W.lap j + W.lap j * W.lap i + X)
  rw [p,q,r,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    ← smul_sub,← smul_sub]
  have k :
      W.gamma i * ((1-W.lap i)*W.diff j + W.diff j*(1-W.lap i))
      - W.gamma j * (W.diff i*(1-W.lap j)+(1-W.lap j)*W.diff i)
      - W.gamma i * W.gamma j * ((1-W.lap i)*(1-W.lap j)+(1-W.lap j)*(1-W.lap i)) =
      -planeK W i j := by unfold planeK planeC; abel
  rw [k,smul_neg,thetaZ_smul,smul_sub Complex.I,ithetaZ_smul,
    hermPart,star_mul,star_sub,star_sub,star_one,(W.lap_sa i).star_eq,(W.lap_sa j).star_eq]
  exact theta_scale θ _ _

theorem theta_exact (ne : i ≠ j)
    (hw : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    thetaA θ • formPair (topU W i) (planeJ W i j) (topV W j) -
      (thetaB θ / 2) • (1:Op I) ≤ star (W.inc i) * W.inc j + star (W.inc j) * W.inc i := by
  have c (k : Axis) : planeC W k = hermPart (W.T k) := by
    rw [planeC,WilsonFrame.lap,sub_sub_cancel]
    rfl
  rw [theta_identity θ hp hu W i j ne hw,formPair,c,c]
  exact theta_lower θ hp hu _ _ _ (theta_anticom_lower θ W i j hw)
    (cos_cos_lower _ _ (W.shiftU i) (W.shiftU j))

/-- One plane contributes a linear penalty with an error of at most 1.02 θ. -/
theorem theta_correction (ne : i ≠ j)
    (hw : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
    θ • formPair (topU W i) (planeJ W i j) (topV W j) -
      (51/50*θ) • (1:Op I) ≤ star (W.inc i) * W.inc j + star (W.inc j) * W.inc i := by
  apply le_trans _ (theta_exact θ hp hu W i j ne hw)
  exact sub_le_sub (smul_le_smul_of_nonneg_right (thetaA_bounds θ hp hu).1
    (plane_range W i j ne).1) (smul_le_smul_of_nonneg_right
      (show thetaB θ/2 ≤ 51/50*θ by linarith [thetaB_bound θ hp hu]) zero_le_one)

#print axioms theta_center
#print axioms theta_shifted_cos
#print axioms theta_anticom_lower
#print axioms thetaZ_smul
#print axioms ithetaZ_smul
#print axioms theta_scale
#print axioms theta_tangent
#print axioms theta_ruleW
#print axioms theta_spin_rules
#print axioms theta_lower
#print axioms theta_identity
#print axioms theta_exact
#print axioms theta_correction
end Actual1655.EvenFlux
