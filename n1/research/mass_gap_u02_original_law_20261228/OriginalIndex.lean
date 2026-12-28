import XuGap.OriginalPlanes

/-!
# The trace index is the difference of the actual two zero-mode counts
-/

noncomputable section
open Matrix Module
namespace XuGap
open ActualFiniteSU2OverlapU01

def plusZero (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) : Submodule ℂ (r.slots → ℂ) :=
  LinearMap.ker (r.actualD U).mulVecLin ⊓ LinearMap.ker (chir - 1).mulVecLin

def minusZero (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) : Submodule ℂ (r.slots → ℂ) :=
  LinearMap.ker (r.actualD U).mulVecLin ⊓ LinearMap.ker (chir + 1).mulVecLin

def originalIndex (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) : ℤ :=
  (finrank ℂ (plusZero r U) : ℤ) - finrank ℂ (minusZero r U)

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem originalPlanes_sum (h : originalActive r U) :
    (originalPlanes h).P + (originalPlanes h).Q - 1 = chir * (1 - r.actualD U) := by
  have hP : (originalPlanes h).P + (originalPlanes h).P = 1 + chir := by
    change signPlane (chir (n := r.geometry.n)) + signPlane chir = 1 + chir
    unfold signPlane
    module
  rw [mul_sub,mul_one,← originalPlanes_difference h]
  rw [show chir = (originalPlanes h).P + (originalPlanes h).P - 1 by rw [hP]; abel]
  abel

theorem originalPlanes_kernel (h : originalActive r U) :
    LinearMap.ker ((originalPlanes h).P - (originalPlanes h).Q).mulVecLin =
      LinearMap.ker (r.actualD U).mulVecLin := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,
    originalPlanes_difference h,← mulVec_mulVec]
  constructor
  · intro hv
    have he := congrArg (fun w => chir *ᵥ w) hv
    dsimp only at he
    rw [mulVec_mulVec _ _ chir,original_chir_square,one_mulVec,mulVec_zero] at he
    exact he
  intro hv
  rw [hv,mulVec_zero]

theorem originalPlanes_plus (h : originalActive r U) : plusZero r U = (originalPlanes h).both := by
  ext v
  rw [plusZero,Submodule.mem_inf,← originalPlanes_kernel h,LinearMap.mem_ker,LinearMap.mem_ker,
    mulVecLin_apply,mulVecLin_apply,sub_mulVec,sub_mulVec,one_mulVec,sub_eq_zero,sub_eq_zero,
    (originalPlanes h).both_iff]
  have he : (originalPlanes h).P *ᵥ v = v ↔ chir *ᵥ v = v := signPlane_positive _ _
  rw [← he]
  exact ⟨fun t => ⟨t.2,t.1.symm.trans t.2⟩,fun t => ⟨t.1.trans t.2.symm,t.1⟩⟩

theorem originalPlanes_minus (h : originalActive r U) :
    minusZero r U = (originalPlanes h).neither := by
  ext v
  rw [minusZero,Submodule.mem_inf,← originalPlanes_kernel h,LinearMap.mem_ker,LinearMap.mem_ker,
    mulVecLin_apply,mulVecLin_apply,sub_mulVec,add_mulVec,one_mulVec,sub_eq_zero,← eq_neg_iff_add_eq_zero,
    (originalPlanes h).neither_iff]
  have he : (originalPlanes h).P *ᵥ v = 0 ↔ chir *ᵥ v = -v := signPlane_negative _ _
  rw [← he]
  exact ⟨fun t => ⟨t.2,t.1.symm.trans t.2⟩,fun t => ⟨t.1.trans t.2.symm,t.1⟩⟩

theorem originalIndex_trace (h : originalActive r U) :
    (chir * (1 - r.actualD U)).trace = (originalIndex r U : ℂ) := by
  rw [← originalPlanes_sum h,ProjectionPair.index,originalIndex,originalPlanes_plus h,
    originalPlanes_minus h,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

theorem originalIndex_split (h : originalActive r U) :
    actualU1Nullity r U = finrank ℂ (plusZero r U) + finrank ℂ (minusZero r U) := by
  rw [actualU1Nullity,← originalPlanes_kernel h,ProjectionPair.nullity,originalPlanes_plus h,
    originalPlanes_minus h]

end XuGap

#print axioms XuGap.originalPlanes_sum
#print axioms XuGap.originalPlanes_kernel
#print axioms XuGap.originalPlanes_plus
#print axioms XuGap.originalPlanes_minus
#print axioms XuGap.originalIndex_trace
#print axioms XuGap.originalIndex_split
