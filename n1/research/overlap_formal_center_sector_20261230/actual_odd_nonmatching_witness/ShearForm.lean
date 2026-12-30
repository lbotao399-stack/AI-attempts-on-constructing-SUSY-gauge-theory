import MatchingGap

/-! Three noncommuting planes. The first two give a spin-sensitive term
and the third gives a one-sided error, all in the signed Wilson convention. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

/- A completed square keeps nine tenths of the spin term.
The second square bounds the error from the two shifts separately. -/
omit [DecidableEq I] in
theorem shear_gram (X E F : Op I) :
    (9/10:ℝ) • formGram X - (18:ℝ) • (formGram E + formGram F)
      ≤ formGram (X + (E + F)) := by
  apply sub_nonneg.mp
  have a := smul_nonneg (show (0:ℝ) ≤ 1/10 by norm_num)
    (formGram_nonneg (X + (10:ℝ) • (E+F)))
  have b := smul_nonneg (show (0:ℝ) ≤ 9 by norm_num) (formGram_nonneg (E-F))
  refine (add_nonneg a b).trans_eq ?_
  simp only [formGram,star_add,star_sub,star_smul,star_trivial,mul_add,add_mul,mul_sub,
    sub_mul,Matrix.smul_mul,Matrix.mul_smul]
  module

/-- Use U† + JV so the two shift errors require no commutation hypothesis. -/
theorem shear_pair (U J V : Op I) (hu : U ∈ unitary (Op I))
    (hj : star J = J) (hs : J * J = 1) (hv : V ∈ unitary (Op I)) :
    (9/10:ℝ) • (1+J) - (18:ℝ) • ((1-hermPart U)+(1-hermPart V)) ≤ formPair U J V := by
  have ju : star J * J = 1 := by rw [hj,hs]
  have gj : formGram (1+J) = (2:ℝ) • (1+J) := by
    rw [(formGram_unit J ju).1,hermPart,hj]
    module
  have gu : formGram (star U-1) = (2:ℝ) • (1-hermPart U) := by
    rw [(formGram_unit (star U) (Unitary.star_mem hu).1).2,hermPart,hermPart,star_star,add_comm]
  have gf : formGram (J * (V-1)) = (2:ℝ) • (1-hermPart V) := by
    rw [formGram_iso _ _ ju,(formGram_unit V hv.1).2]
  have s := shear_gram (1+J) (star U-1) (J * (V-1))
  have e : 1 + J + (star U-1 + J * (V-1)) = star U + J * V := by
    rw [mul_sub,mul_one]
    abel
  have ga : formGram (star U + J * V) = (2:ℝ) • formPair U J V := by
    rw [← formGram_iso U _ hu.1,mul_add,hu.2,← mul_assoc]
    exact (formGram_unit _ (formPair_unit U J V hu.1 hj hs hv.1)).1
  rw [e,ga,gj,gu,gf] at s
  have t := smul_le_smul_of_nonneg_left s (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [smul_smul (1/2:ℝ) (2:ℝ),show (1/2:ℝ)*2=1 by norm_num,one_smul] at t
  exact le_trans (le_of_eq (by module)) t

theorem shear_plane_spin (W : WilsonFrame I) (i j : Axis) (ne : i ≠ j) :
    (9/5:ℝ) • planeSelector W i j - (18:ℝ) • (W.lap i + W.lap j) ≤ spinPenalty W i j := by
  have h := shear_pair _ _ _ (topU_unitary W i) (planeJ_star W i j ne)
    (planeJ_sq W i j ne) (topV_unitary W j)
  rw [topU_herm,topV_herm,sub_sub_cancel,sub_sub_cancel] at h
  rw [planeSelector,smul_smul,show (9/5:ℝ)*(1/2)=9/10 by norm_num]
  exact h

theorem shear_spin (W : WilsonFrame I) :
    (9/5:ℝ) • spinSelector W - (18:ℝ) • scalarLap W ≤ bothPlanes W := by
  have h : scalarLap W = W.lap 0 + W.lap 1 + (W.lap 2 + W.lap 3) := by
    rw [scalarLap,← scalarLap_formula,Fin.sum_univ_four]
    abel
  rw [h,spinSelector,smul_add,smul_add,add_sub_add_comm]
  exact add_le_add (shear_plane_spin W 0 1 (by decide)) (shear_plane_spin W 2 3 (by decide))

theorem shear_error (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 1/1000) :
    thetaB θ ≤ 401/200*θ := by
  have s : θ ≤ 16/1000 := by linarith
  obtain ⟨a,b⟩ := thetaA_bounds θ hp s
  have c := (Harper.trig_a hp s).2
  rw [Harper.a,div_le_iff₀ hp] at c
  have d := (sq_le_sq₀ (show 0 ≤ thetaA θ by linarith)
    (show 0 ≤ 1001/1000*θ by linarith)).mpr b
  rw [thetaB,show thetaTan θ = thetaA θ/2 by unfold thetaA; ring]
  nlinarith [mul_le_mul_of_nonneg_right hu hp.le]

/-- The oriented Clifford product identifies the positive grading subspace.
An arbitrary Wilson frame need not come with this orientation. -/
theorem shear_graded (W : WilsonFrame I)
    (orient : W.chir = -(planeJ W 0 1 * planeJ W 2 3))
    (v : I → ℂ) (hv : W.chir *ᵥ v = v) : spinSelector W *ᵥ v = v := by
  have h := congrArg (fun x => planeJ W 0 1 *ᵥ x) hv
  rw [orient,Matrix.neg_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
    ← mul_assoc,planeJ_sq W 0 1 (by decide),one_mul] at h
  have e : spinSelector W = 1 + (1/2:ℝ) • (planeJ W 0 1 + planeJ W 2 3) := by
    unfold spinSelector planeSelector planeJ
    module
  rw [e,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.add_mulVec,
    ← h,neg_add_cancel,smul_zero,add_zero]

theorem shear_positive {N : Side} (l : Label) (α : Axis → ℝ)
    (v : LineSite N → ℂ) (hv : (firstLine N l α).chir *ᵥ v = v) :
    spinSelector (firstLine N l α) *ᵥ v = v := by
  apply shear_graded _ _ v hv
  rw [planeJ,planeJ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.I_mul_I,neg_smul,one_smul,neg_neg]
  let S := spin N (Fin 1)
  change S grading = S (gammaOp 0) * S (gammaOp 1) * (S (gammaOp 2) * S (gammaOp 3))
  unfold S
  rw [spin_mul,spin_mul,spin_mul,grading_rule,mul_assoc (gammaOp 0 * gammaOp 1)]

variable [Nonempty I]

/-- The third spin penalty is retained here so the bound can be
strengthened without changing the signed commutator expansion. -/
theorem shear_square_full (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 1/1000)
    (h01 : W.T 0 * W.T 1 = thetaQ θ • (W.T 1 * W.T 0))
    (h02 : W.T 0 * W.T 2 = thetaQ θ • (W.T 2 * W.T 0))
    (h23 : W.T 2 * W.T 3 = thetaQ θ • (W.T 3 * W.T 2))
    (h03 : W.T 0 * W.T 3 = W.T 3 * W.T 0)
    (h12 : W.T 1 * W.T 2 = W.T 2 * W.T 1)
    (h13 : W.T 1 * W.T 3 = W.T 3 * W.T 1) :
    (1-301/100*θ) • (1:Op I) + θ • (bothPlanes W + spinPenalty W 0 2) ≤ W.H * W.H := by
  have s : θ ≤ 16/1000 := by linarith
  have pair (i j : Axis) (ne : i ≠ j)
      (h : W.T i * W.T j = thetaQ θ • (W.T j * W.T i)) :
      θ • spinPenalty W i j - (thetaB θ/2) • (1:Op I) ≤ crossInc W i j := by
    apply le_trans _ (theta_exact θ hp s W i j ne h)
    exact sub_le_sub (smul_le_smul_of_nonneg_right
      (thetaA_bounds θ hp s).1 (plane_range W i j ne).1) le_rfl
  have e := smul_le_smul_of_nonneg_right
    (show 1-301/100*θ ≤ 1-3*(thetaB θ/2) by linarith [shear_error θ hp hu])
    (zero_le_one : (0:Op I) ≤ 1)
  rw [cross_sum]
  apply le_trans (add_le_add e le_rfl)
  apply le_trans _ (add_le_add
    (add_le_add (le_refl (1:Op I)) (add_le_add (pair 0 1 (by decide) h01) (pair 2 3 (by decide) h23)))
    (add_le_add (add_le_add (pair 0 2 (by decide) h02) (cross_good _ _ _ (by decide) h03))
      (add_le_add (cross_good _ _ _ (by decide) h12) (cross_good _ _ _ (by decide) h13))))
  exact le_of_eq (by unfold bothPlanes; module)

theorem shear_square (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 1/1000)
    (h01 : W.T 0 * W.T 1 = thetaQ θ • (W.T 1 * W.T 0))
    (h02 : W.T 0 * W.T 2 = thetaQ θ • (W.T 2 * W.T 0))
    (h23 : W.T 2 * W.T 3 = thetaQ θ • (W.T 3 * W.T 2))
    (h03 : W.T 0 * W.T 3 = W.T 3 * W.T 0)
    (h12 : W.T 1 * W.T 2 = W.T 2 * W.T 1)
    (h13 : W.T 1 * W.T 3 = W.T 3 * W.T 1) :
    (1-304/100*θ) • (1:Op I) + θ • bothPlanes W ≤ W.H * W.H := by
  apply le_trans _ (shear_square_full W θ hp hu h01 h02 h23 h03 h12 h13)
  exact add_le_add (smul_le_smul_of_nonneg_right (by linarith) zero_le_one)
    (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right
      (plane_range W 0 2 (by decide)).1) hp.le)

#print axioms shear_gram
#print axioms shear_pair
#print axioms shear_plane_spin
#print axioms shear_spin
#print axioms shear_error
#print axioms shear_graded
#print axioms shear_positive
#print axioms shear_square_full
#print axioms shear_square
end Actual1655.EvenFlux
