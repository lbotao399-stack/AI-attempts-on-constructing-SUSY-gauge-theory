import XuGap.ActualU2FlatKinetic
import XuGap.ActualU2VacuumSign
import Mathlib.LinearAlgebra.Matrix.DotProduct
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2FlatInvertibility
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexOrder
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01 ActualU1AdmittedPolarityU01
open ActualU2GaugeMass ActualU2FlatKinetic ActualU2AdmittedSkew ActualU2PfaffianBinomial ActualU2GWAlgebra
variable {n:ℕ} [NeZero n]

theorem matrix_scalar_unit (c:ℂ) (hc:c≠0) : IsUnit (c • (1:Op n)) := by
  rw [←Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (Op n))

theorem binMatrix_selfadjoint (Z:Op n) (h:‖Z‖<1) (hz:star Z=Z) : star (binMatrix Z)=binMatrix Z := by
  have hs := (binMatrix_abs_summable Z h).of_norm.hasSum
  let s : Set (Op n) := {B | star B=B}
  have hc : IsClosed s := isClosed_eq continuous_star continuous_id
  apply hc.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro t
  change star (∑ k ∈ t, (signCoeff k:ℂ) • Z^k)=∑ k ∈ t, (signCoeff k:ℂ) • Z^k
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [star_smul,star_pow,hz,show star (signCoeff k:ℂ)=(signCoeff k:ℂ) from Complex.conj_ofReal _]

theorem binMatrix_unit (Z:Op n) (h:‖Z‖<1) : IsUnit (binMatrix Z) := by
  exact matrix_isUnit_right_inv _ ((binMatrix Z)*(1-Z)) (by rw [←mul_assoc,binMatrix_square_mul Z h])

theorem normal_unit_of_difference (D:Op n) (hn:star D*D=D*star D) (hu:IsUnit (D-star D)) : IsUnit D := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  let w := u-v
  have hw : D *ᵥ w=0 := by simp [w,Matrix.mulVec_sub,huv]
  have h0 : (D*star D) *ᵥ w=0 := by rw [←hn,←Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero]
  have hs : star D *ᵥ w=0 := (Matrix.self_mul_conjTranspose_mulVec_eq_zero D w).mp h0
  have hwd : (D-star D) *ᵥ w=0 := by rw [Matrix.sub_mulVec,hw,hs,sub_self]
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
  have hz : w=0 := hinj (hwd.trans (Matrix.mulVec_zero _).symm)
  exact sub_eq_zero.mp hz

theorem flat_overlap_unit (g:Geometry) (β:ℝ) : IsUnit (overlap (identityConfig g.n)) := by
  let U:=identityConfig g.n
  let X:=wilsonX U
  let H:=wilsonH U
  let Z:=slack H
  let B:=binMatrix Z
  have hg : gaugeDensity β U≠0 := (identity_gauge_positive β).ne'
  have hz : ‖Z‖<1 := (actual_slack_admitted β U hg).trans_lt (by norm_num)
  have hH : H^2=star X*X := by
    rw [pow_two]
    exact (actualWilsonFrame U).H_square
  have hZ : star Z=Z := by
    unfold Z slack
    have hHs : star H=H := actual_wilson_hermitian U
    rw [star_sub,star_one,star_smul,star_pow,hHs,show star (1/256:ℂ)=1/256 by norm_num]
  have hBs : star B=B := binMatrix_selfadjoint Z hz hZ
  have hBu : IsUnit B := binMatrix_unit Z hz
  have hnorm : Commute X (star X) := flat_X_normal
  have hXs : Commute (star X) B := binMatrix_commute_of Z (star X) hz (by
    dsimp [Z,slack]
    rw [hH]
    exact (Commute.one_right _).sub_right (((Commute.refl _).mul_right hnorm.symm).smul_right _))
  have hD : overlap U=(1/2:ℂ) • (1+(1/16:ℂ) • (X*B)) := by
    unfold overlap polarity
    change (1/2:ℂ) • (1+chir*((1/16:ℂ) • H*B))=_
    rw [←mul_assoc,mul_smul_comm,show chir*H=X by change chir*(chir*X)=X; rw [←mul_assoc,actual_chir_sq,one_mul],smul_mul_assoc]
  have ha : X-star X=(2:ℂ) • kinetic g.n := by
    dsimp [X,U]
    rw [flat_X_parts,star_add,WilsonEven_star,kinetic_star]
    module
  have hdiff : overlap U-star (overlap U)=((1/16:ℂ) • (1:Op g.n))*kinetic g.n*B := by
    rw [hD,star_smul,star_add,star_one,star_smul,star_mul,hBs,show star (1/2:ℂ)=1/2 by norm_num,
      show star (1/16:ℂ)=1/16 by norm_num,←hXs.eq,←smul_sub,add_sub_add_left_eq_sub,←smul_sub,←sub_mul,ha]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]
    module
  have hu : IsUnit (overlap U-star (overlap U)) := by
    rw [hdiff]
    exact ((matrix_scalar_unit (1/16) (by norm_num)).mul (kinetic_unit g)).mul hBu
  exact normal_unit_of_difference _ (actual_overlap_normal β U hg) hu

#print axioms matrix_scalar_unit
#print axioms binMatrix_selfadjoint
#print axioms binMatrix_unit
#print axioms normal_unit_of_difference
#print axioms flat_overlap_unit
end
end XuGap.ActualU2FlatInvertibility
