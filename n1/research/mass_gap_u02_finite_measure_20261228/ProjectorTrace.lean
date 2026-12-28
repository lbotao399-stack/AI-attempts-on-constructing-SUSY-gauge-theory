import XuGap.ModeCount
import Mathlib.LinearAlgebra.Trace

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# A trace computation for a finite idempotent, without a choice of orientation
-/

open Module
variable {I : Type} [Fintype I] [DecidableEq I]

theorem trace_matrix (A : Matrix I I ℂ) :
    LinearMap.trace ℂ _ A.mulVecLin = A.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
    Matrix.mulVecLin_apply,Matrix.mulVec_single]
  simp

theorem trace_projection (P : Matrix I I ℂ) (h : P * P = P) :
    P.trace = (finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) := by
  let f := P.mulVecLin
  have t : f.rangeRestrict ∘ₗ (LinearMap.range f).subtype = (LinearMap.id (R := ℂ)) := by
    apply LinearMap.ext
    rintro ⟨y,⟨x,rfl⟩⟩
    apply Subtype.ext
    change P *ᵥ (P *ᵥ x) = P *ᵥ x
    rw [Matrix.mulVec_mulVec,h]
  have g := LinearMap.trace_comp_comm' f.rangeRestrict (LinearMap.range f).subtype
  rw [t,LinearMap.trace_id] at g
  rw [← trace_matrix]
  exact g

theorem projection_range (P : Matrix I I ℂ) (h : P * P = P) :
    LinearMap.range P.mulVecLin = LinearMap.ker (1-P).mulVecLin := by
  ext v
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,
    sub_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,h]
  · intro hv
    exact ⟨v,hv.symm⟩

#print axioms XuGap.OriginalMeasure.trace_matrix
#print axioms XuGap.OriginalMeasure.trace_projection
#print axioms XuGap.OriginalMeasure.projection_range

end XuGap.OriginalMeasure
