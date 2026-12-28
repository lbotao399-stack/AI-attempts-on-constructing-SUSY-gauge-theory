import XuGap.AxialTrace

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Positive and negative eigenvalue-one counts of the axial operator
-/

variable {I : Type} [Fintype I] [DecidableEq I]
def fixedDim (Q : Matrix I I ℂ) : ℕ := Module.finrank ℂ (LinearMap.ker (1-Q).mulVecLin)
def chirProj (P Q : Matrix I I ℂ) := (1/2:ℂ) • (P + Q*P)

variable {H Q P : Matrix I I ℂ}

theorem axial_square_on (p : ZeroProjection H P) (a : Axial H Q) :
    Q * (Q * P) = P := by
  have t := congrArg (fun M => M * P) a.circle
  simpa only [add_mul,mul_assoc,p.right,mul_zero,zero_add,one_mul] using t

theorem chirProj_image (p : ZeroProjection H P) (a : Axial H Q) :
    Q * chirProj P Q = chirProj P Q := by
  rw [chirProj,Algebra.mul_smul_comm,mul_add,axial_square_on p a,add_comm]

theorem chirProj_fixed (p : ZeroProjection H P) (a : Axial H Q) (v : I → ℂ)
    (hv : Q *ᵥ v = v) : chirProj P Q *ᵥ v = v := by
  have t := p.fixed v (a.fixed_vector v hv)
  rw [chirProj,Matrix.smul_mulVec_assoc,Matrix.add_mulVec,← Matrix.mulVec_mulVec,t,hv]
  module

theorem chirProj_sq (p : ZeroProjection H P) (a : Axial H Q) :
    chirProj P Q * chirProj P Q = chirProj P Q := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec]
  apply chirProj_fixed p a
  rw [Matrix.mulVec_mulVec,chirProj_image p a]

theorem chirProj_trace (p : ZeroProjection H P) (a : Axial H Q) :
    (chirProj P Q).trace = (fixedDim Q:ℂ) := by
  have t : LinearMap.range (chirProj P Q).mulVecLin = LinearMap.ker (1-Q).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
    constructor
    · rintro ⟨w,rfl⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,chirProj_image p a]
    · intro hv
      exact ⟨v,chirProj_fixed p a v hv.symm⟩
  rw [trace_projection _ (chirProj_sq p a),t]
  rfl

theorem count_formula [Nonempty I] (a : Axial H Q) :
    (fixedDim Q : ℂ) + (fixedDim (-Q):ℂ) =
        (Module.finrank ℂ (LinearMap.ker H.mulVecLin):ℂ) ∧
    (fixedDim Q : ℂ) - (fixedDim (-Q):ℂ) = Q.trace := by
  obtain ⟨P,p⟩ := projection_exists a.herm
  rw [← chirProj_trace p a,← chirProj_trace p a.neg,← p.trace]
  simp only [chirProj,neg_mul,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_neg,
    p.trace_axial a,smul_eq_mul]
  constructor <;> ring

#print axioms XuGap.OriginalMeasure.axial_square_on
#print axioms XuGap.OriginalMeasure.chirProj_image
#print axioms XuGap.OriginalMeasure.chirProj_fixed
#print axioms XuGap.OriginalMeasure.chirProj_sq
#print axioms XuGap.OriginalMeasure.chirProj_trace
#print axioms XuGap.OriginalMeasure.count_formula

end XuGap.OriginalMeasure
