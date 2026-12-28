import XuGap.ActualU2APShiftPower
import XuGap.ActualU2AdmittedSkew
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.NoncommRing
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU2FlatKinetic
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01 ActualU1BlockShiftU01
open ActualU2GaugeMass ActualU2APShiftPower
variable {n:ℕ} [NeZero n]

theorem matrix_isUnit_right_inv (A B:Op n) (h:A*B=1) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).2
  exact isUnit_of_mul_eq_one _ B.det (by rw [←Matrix.det_mul,h,Matrix.det_one])

theorem flat_shift_commute (μ ν:Fin 4) : Commute (shift (identityConfig n) μ) (shift (identityConfig n) ν) := by
  by_cases h:μ=ν
  · subst ν; exact Commute.refl _
  unfold Commute SemiconjBy
  rw [identity_shift_block,identity_shift_block,blockShift_mul,blockShift_mul,advancePerm_comm μ ν]
  apply congrArg (blockShift _) 
  funext x
  change (spinSeam x μ • (1:FiberM))*(spinSeam (advance x μ) ν • 1) = (spinSeam x ν • 1)*(spinSeam (advance x ν) μ • 1)
  rw [seam_other x μ ν h, seam_other x ν μ (Ne.symm h)]
  simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

def flatFrame (n:ℕ) [NeZero n] := actualWilsonFrame (identityConfig n)

theorem flat_diff_commute (μ ν:Fin 4) : Commute ((flatFrame n).diff μ) ((flatFrame n).diff ν) := by
  let W:=flatFrame n
  have h : Switch (W.T μ) (W.T ν) 0 := Switch.fromCommute (flat_shift_commute μ ν)
  have hh := W.diff_switch (W.diff_switch h).symm
  change ‖W.diff ν*W.diff μ-W.diff μ*W.diff ν‖≤0 at hh
  have hz : W.diff ν*W.diff μ-W.diff μ*W.diff ν=0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  exact (sub_eq_zero.mp hz).symm

theorem flat_lap_diff_commute (μ ν:Fin 4) : Commute ((flatFrame n).lap μ) ((flatFrame n).diff ν) := by
  let W:=flatFrame n
  have h : Switch (W.T ν) (W.T μ) 0 := Switch.fromCommute (flat_shift_commute ν μ)
  have hh := W.lap_switch (W.diff_switch h).symm
  change ‖W.lap μ*W.diff ν-W.diff ν*W.lap μ‖≤0 at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

theorem flat_diff_unit (g:Geometry) (μ:Fin 4) : IsUnit ((flatFrame g.n).diff μ) := by
  let T:=shift (identityConfig g.n) μ
  have hpow : T^g.n= -1 := identity_shift_ap_power (show 1<g.n by have:=g.lower; omega) μ
  obtain ⟨k,hk⟩ := g.even
  have hTk : (T^2)^k= -1 := by rw [←pow_mul,show 2*k=g.n by omega,hpow]
  let R : Op g.n := (1/2:ℂ) • (∑ i ∈ Finset.range k,(T^2)^i)
  have hR : R*(1-T^2)=1 := by
    unfold R
    rw [smul_mul_assoc,geom_sum_mul_neg,hTk,sub_neg_eq_add]
    module
  have hU : IsUnit (1-T^2) := by
    have hd := congrArg Matrix.det hR
    rw [Matrix.det_mul,Matrix.det_one] at hd
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_eq_one_right _ _ hd)
  have hT : IsUnit (star T) := matrix_isUnit_right_inv _ T (actual_shift_unitaryL _ μ)
  have hcoeff : IsUnit ((-1/2:ℂ) • (1:Op g.n)) := by
    rw [←Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (-1/2:ℂ)≠0)).map (algebraMap ℂ (Op g.n))
  have he : (flatFrame g.n).diff μ=((-1/2:ℂ) • (1:Op g.n))*star T*(1-T^2) := by
    change (1/2:ℂ) • (T-star T)=_
    rw [smul_mul_assoc,one_mul,smul_mul_assoc,mul_sub,mul_one,pow_two,←mul_assoc,
      actual_shift_unitaryL,one_mul]
    module
  rw [he]
  exact (hcoeff.mul hT).mul hU

def kinetic (n:ℕ) [NeZero n] : Op n := ∑ μ:Fin 4,(flatFrame n).gamma μ*(flatFrame n).diff μ
def WilsonEven (n:ℕ) [NeZero n] : Op n := -1+∑ μ:Fin 4,(flatFrame n).lap μ

theorem kinetic_star : star (kinetic n)= -kinetic n := by
  unfold kinetic
  rw [star_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let W:=flatFrame n
  change star (W.gamma i*W.diff i)=-(W.gamma i*W.diff i)
  rw [star_mul,W.gammaSA,W.diff_skew,neg_mul,←(W.spin_diff i i).eq]

theorem WilsonEven_star : star (WilsonEven n)=WilsonEven n := by
  unfold WilsonEven
  simp only [star_add,star_neg,star_one,star_sum,WilsonFrame.lap_star]

theorem kinetic_pair_cancel (μ ν:Fin 4) (h:μ≠ν) :
    (flatFrame n).gamma μ*(flatFrame n).diff μ*((flatFrame n).gamma ν*(flatFrame n).diff ν)+
    (flatFrame n).gamma ν*(flatFrame n).diff ν*((flatFrame n).gamma μ*(flatFrame n).diff μ)=0 := by
  let W:=flatFrame n
  change W.gamma μ*W.diff μ*(W.gamma ν*W.diff ν)+W.gamma ν*W.diff ν*(W.gamma μ*W.diff μ)=0
  have hpair (i j:Fin 4) : W.gamma i*W.diff i*(W.gamma j*W.diff j)=(W.gamma i*W.gamma j)*(W.diff i*W.diff j) := by
    rw [mul_assoc,←mul_assoc (W.diff i),←(W.spin_diff j i).eq,mul_assoc,←mul_assoc]
  rw [hpair,hpair,W.cliff μ ν h,(flat_diff_commute μ ν).eq]
  simp [neg_mul,W]

theorem kinetic_self_mul (μ:Fin 4) :
    (flatFrame n).gamma μ*(flatFrame n).diff μ*((flatFrame n).gamma μ*(flatFrame n).diff μ)=
    (flatFrame n).diff μ*(flatFrame n).diff μ := by
  let W:=flatFrame n
  change W.gamma μ*W.diff μ*(W.gamma μ*W.diff μ)=W.diff μ*W.diff μ
  rw [mul_assoc,←mul_assoc (W.diff μ),←(W.spin_diff μ μ).eq,mul_assoc,←mul_assoc,W.gammaSq,one_mul]

theorem kinetic_square : kinetic n * kinetic n = ∑ i:Fin 4,(flatFrame n).diff i*(flatFrame n).diff i := by
  let W:=flatFrame n
  let B (i:Fin 4):Op n := W.gamma i*W.diff i
  change (∑ i,B i)*(∑ i,B i)=_
  have h : (∑ i,B i)*(∑ i,B i)=
      (B 0*B 0+B 1*B 1+B 2*B 2+B 3*B 3)+
      (B 0*B 1+B 1*B 0)+(B 0*B 2+B 2*B 0)+(B 0*B 3+B 3*B 0)+
      (B 1*B 2+B 2*B 1)+(B 1*B 3+B 3*B 1)+(B 2*B 3+B 3*B 2) := by
    simp only [Fin.sum_univ_four]
    noncomm_ring
  rw [h]
  have hcancel (i j:Fin 4) (hij:i≠j) : B i*B j+B j*B i=0 := kinetic_pair_cancel i j hij
  have hs (i:Fin 4) : B i*B i=W.diff i*W.diff i := kinetic_self_mul i
  rw [hcancel 0 1 (by decide),hcancel 0 2 (by decide),hcancel 0 3 (by decide),
    hcancel 1 2 (by decide),hcancel 1 3 (by decide),hcancel 2 3 (by decide)]
  simp [hs,Fin.sum_univ_four,W]

theorem kinetic_gram : star (kinetic n)*kinetic n =
    ∑ i:Fin 4, star ((flatFrame n).diff i)*(flatFrame n).diff i := by
  rw [kinetic_star,neg_mul,kinetic_square,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(flatFrame n).diff_skew,neg_mul]

theorem kinetic_unit (g:Geometry) : IsUnit (kinetic g.n) := by
  have h (i:Fin 4) : (star ((flatFrame g.n).diff i)*(flatFrame g.n).diff i).PosDef := by
    let B := (flatFrame g.n).diff i
    have hi := Matrix.mulVec_injective_iff_isUnit.mpr (flat_diff_unit g i)
    have hh := (Matrix.PosDef.one (n:=Slot g.n) (R:=ℂ)).conjTranspose_mul_mul_same hi
    simpa [B,Matrix.star_eq_conjTranspose] using hh
  have hG : (star (kinetic g.n)*kinetic g.n).PosDef := by
    rw [kinetic_gram,Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  have hh : IsUnit (star (kinetic g.n)*kinetic g.n) := hG.isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).2
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hh
  rw [Matrix.det_mul] at hd
  exact isUnit_of_mul_isUnit_right hd

theorem WilsonEven_commute_kinetic : Commute (WilsonEven n) (kinetic n) := by
  let W:=flatFrame n
  unfold WilsonEven kinetic
  change (-1+∑ i,W.lap i)*(∑ j,W.gamma j*W.diff j)=(∑ j,W.gamma j*W.diff j)*(-1+∑ i,W.lap i)
  simp only [add_mul,mul_add,neg_mul,mul_neg,one_mul,mul_one,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact ((W.spin_lap i j).symm.mul_right (flat_lap_diff_commute j i)).eq

theorem flat_X_parts : wilsonX (identityConfig n)=WilsonEven n+kinetic n := by
  unfold wilsonX WilsonEven kinetic
  change -1 + ∑ i,((flatFrame n).lap i+(flatFrame n).gamma i*(flatFrame n).diff i)=_
  rw [Finset.sum_add_distrib,add_assoc]

theorem flat_X_normal : Commute (wilsonX (identityConfig n)) (star (wilsonX (identityConfig n))) := by
  rw [flat_X_parts,star_add,WilsonEven_star,kinetic_star]
  unfold Commute SemiconjBy
  simp only [add_mul,mul_add,mul_neg,neg_mul,neg_neg]
  rw [WilsonEven_commute_kinetic.eq]
  abel

#print axioms kinetic_square
#print axioms kinetic_gram
#print axioms kinetic_unit
#print axioms WilsonEven_commute_kinetic
#print axioms flat_X_parts
#print axioms flat_X_normal
#print axioms matrix_isUnit_right_inv
#print axioms flat_shift_commute
#print axioms flat_diff_commute
#print axioms flat_lap_diff_commute
#print axioms flat_diff_unit
#print axioms kinetic_star
#print axioms WilsonEven_star
#print axioms kinetic_pair_cancel
#print axioms kinetic_self_mul
end
end XuGap.ActualU2FlatKinetic
