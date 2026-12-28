import XuGap.AuxiliaryProducts

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The centered source chart is a linear equivalence

The fourth power of the phase is one. The inverse pulls off the
contact cancellation and then recovers the original field ket.
-/

variable {I : Type}

def untilt (a : Bra I) : Bra I := tilt (tilt (tilt a))

theorem tilt_four (a : Bra I) : tilt (untilt a) = a := by
  unfold untilt
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c => simp only [Algebra.algebraMap_eq_smul_one,map_smul,tilt_empty]
  | add a b ih jh => simp only [map_add,ih,jh]
  | mul_ι f a ih =>
    change tilt (tilt (tilt (tilt (raw f a)))) = raw f a
    simp only [tilt_raw,map_smul,smul_smul,ih,neg_mul_neg,Complex.I_mul_I,
      neg_mul,mul_neg,mul_one,one_mul,neg_neg,one_smul]

variable {n : ℕ} [NeZero n]

def sourceBasis (n : ℕ) [NeZero n] : Bra (Slot n) ≃ₗ[ℂ] Bra (Slot n) where
  toLinearMap := twisted (auxiliary n)
  invFun a := sourceAction (contact n) (untilt a)
  left_inv a := by
    change sourceAction (contact n) (tilt (untilt (sourceAction (auxiliary n) a))) = a
    rw [tilt_four,← Module.End.mul_apply,← map_mul,contact_cancel,map_one,Module.End.one_apply]
  right_inv a := by
    change tilt (sourceAction (auxiliary n) (sourceAction (contact n) (untilt a))) = a
    change tilt ((sourceAction (auxiliary n) * sourceAction (contact n)) (untilt a)) = a
    rw [← map_mul,auxiliary_cancel,map_one,Module.End.one_apply,tilt_four]

def chart (n : ℕ) [NeZero n] : Ket (Slot n) ≃ₗ[ℂ] Ket (Slot n) where
  toFun W := W.comp (sourceBasis n).toLinearMap
  invFun W := W.comp (sourceBasis n).symm.toLinearMap
  left_inv W := LinearMap.ext fun a => congrArg W ((sourceBasis n).apply_symm_apply a)
  right_inv W := LinearMap.ext fun a => congrArg W ((sourceBasis n).symm_apply_apply a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_apply (W : Ket (Slot n)) (a : Bra (Slot n)) :
    chart n W a = W (twisted (auxiliary n) a) := rfl

theorem chart_empty (W : Ket (Slot n)) : chart n W 1 = W 1 := by
  rw [chart_apply,twisted,LinearMap.comp_apply,auxiliary_shear.empty,tilt_empty]

theorem chart_original (U : Config n) : chart n (original U) = centeredSource U := rfl

def reference (n : ℕ) [NeZero n] : Ket (Slot n) := gaussian charge

theorem chart_reference (e : Even n) : chart n (reference n) = unitSource :=
  plus_inverse e

#print axioms XuGap.OriginalMeasure.Occupied.tilt_four
#print axioms XuGap.OriginalMeasure.Occupied.chart_apply
#print axioms XuGap.OriginalMeasure.Occupied.chart_empty
#print axioms XuGap.OriginalMeasure.Occupied.chart_original
#print axioms XuGap.OriginalMeasure.Occupied.chart_reference

end XuGap.OriginalMeasure.Occupied
