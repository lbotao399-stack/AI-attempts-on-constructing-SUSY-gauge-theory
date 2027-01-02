import Su2Schur.Identity

/-! The mean and the Schur response are mutually inverse on the actual zero modes. Only the augmented fine matrix is inverted. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


variable (D : Op l) (J : Matrix (Slot n) (Slot l) ℂ)

theorem response_times (ha : IsUnit (augmented D J)) :
    response D J * J = 1 - (augmented D J)⁻¹ * D := by
  rw [response,Matrix.mul_assoc,show Jᵀ * precision n * J = augmented D J - D from
    (add_sub_cancel_left _ _).symm,Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ha)]

theorem original_times (ha : IsUnit (augmented D J)) :
    D * response D J = Jᵀ * reduced D J := by
  have he : augmented D J * response D J = Jᵀ * precision n := by
    rw [response,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),
      Matrix.one_mul]
  rw [augmented,Matrix.add_mul] at he
  rw [reduced,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact eq_sub_of_add_eq he

theorem forward (ha : IsUnit (augmented D J)) (v : Test (Slot l)) (hv : D *ᵥ v = 0) :
    response D J *ᵥ (J *ᵥ v) = v ∧ reduced D J *ᵥ (J *ᵥ v) = 0 := by
  have h : response D J *ᵥ (J *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,response_times D J ha,Matrix.sub_mulVec,Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero,sub_zero]
  refine ⟨h,?_⟩
  rw [reduced,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,h,← Matrix.mulVec_mulVec,sub_self]

theorem backward (ha : IsUnit (augmented D J)) (v : Test (Slot n)) (hv : reduced D J *ᵥ v = 0) :
    J *ᵥ (response D J *ᵥ v) = v ∧ D *ᵥ (response D J *ᵥ v) = 0 := by
  constructor
  · have hi : (-(1/3:ℂ) • charge) * precision n = 1 := by
      rw [precision,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        show -(1/3:ℂ)*3 = -1 by norm_num,neg_one_smul,← Matrix.neg_mul,charge_inverse]
    rw [reduced,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,sub_eq_zero] at hv
    have hx := congrArg (fun u => (-(1/3:ℂ) • charge) *ᵥ u) hv
    dsimp only at hx
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hi,Matrix.one_mulVec,Matrix.one_mulVec] at hx
    exact hx.symm
  rw [Matrix.mulVec_mulVec,original_times D J ha,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

/-- Both directions act on the original slot vectors, including their multiplicity. -/
def zeroModes (ha : IsUnit (augmented D J)) :
    LinearMap.ker D.mulVecLin ≃ₗ[ℂ] LinearMap.ker (reduced D J).mulVecLin where
  toFun x := ⟨J *ᵥ x.val,(forward D J ha _ x.property).2⟩
  invFun y := ⟨response D J *ᵥ y.val,(backward D J ha _ y.property).2⟩
  left_inv x := Subtype.ext (forward D J ha _ x.property).1
  right_inv y := Subtype.ext (backward D J ha _ y.property).1
  map_add' _ _ := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.mulVec_smul _ _ _)

theorem kernel_equivalence (ha : IsUnit (augmented D J)) :
    Module.finrank ℂ (LinearMap.ker D.mulVecLin) =
    Module.finrank ℂ (LinearMap.ker (reduced D J).mulVecLin) :=
  (zeroModes D J ha).finrank_eq

end XuGap.Su2Construction.Schur
end
