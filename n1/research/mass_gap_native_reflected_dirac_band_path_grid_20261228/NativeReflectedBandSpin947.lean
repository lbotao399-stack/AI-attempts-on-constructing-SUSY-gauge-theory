import XuGap.NativeReflectedBandVector947
import XuGap.NativeReflectedDirac947
import XuGap.NativeDonorBandBridge947
namespace XuGap.NativeReflectedBandSpin947
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.NativeDonorSpinBridge947 XuGap.NativeReflectedDirac947
open XuGap.NativeSmoothBandSpin947 XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeReflectedBandVector947
open XuGap.NativeDonorBandBridge947

theorem graphEnergy_reflect (p:Fin 4→ℝ):graphEnergy (reflMom p)=graphEnergy p:=by
  unfold graphEnergy realGraphSize
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:i=2 <;> simp [reflMom,h]

theorem reflected_slash (p:Fin 4→ℝ) (u:Spin):
    realSlash (reflMom p) (reflectSpin u)=reflectSpin (realSlash p u):=by
  rw [realSlash_apply,realSlash_apply]
  change _=SCLM (∑ i:Fin 4,(p i:ℂ) • gamma i u)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [reflectSpin_gamma,map_smul]
  change ((reflMom p i:ℝ):ℂ) • (reflectSign i • reflectSpin (gamma i u))=
    (p i:ℂ) • reflectSpin (gamma i u)
  rw [smul_smul]
  congr 1
  by_cases h:i=2 <;> simp [reflMom,h,reflectSign]

theorem reflected_graphOverlap (p:Fin 4→ℝ) (u:Spin):
    graphOverlap (reflMom p) (reflectSpin u)=reflectSpin (graphOverlap p u):=by
  unfold graphOverlap
  change (graphEnergy (reflMom p):ℂ) • reflectSpin u+
    (Complex.I*(graphEnergy (reflMom p):ℂ)) • realSlash (reflMom p) (reflectSpin u)=
    SCLM ((graphEnergy p:ℂ) • u+(Complex.I*(graphEnergy p:ℂ)) • realSlash p u)
  rw [graphEnergy_reflect,reflected_slash,map_add,map_smul,map_smul]
  rfl

theorem reflMom_zero_iff (p:Fin 4→ℝ):reflMom p=0↔p=0:=by
  constructor
  · intro h
    have h':reflMom (reflMom p)=reflMom 0:=congrArg reflMom h
    rw [reflMom_involution] at h'
    have hzero:reflMom 0=0:=by funext i;by_cases hi:i=2 <;> simp [reflMom,hi]
    rw [hzero] at h'
    exact h'
  · rintro rfl;funext i;by_cases h:i=2 <;> simp [reflMom,h]

/-- Actual smooth centered native graph intertwiner under the
coordinate3 reflection and original donor spin coordinate change. -/
theorem reflected_donorBand (k:ℕ) (p:Fin 4→ℝ) (u:Spin):
    donorSmoothBand k (reflMom p) (bridge (reflectSpin u))=
      bridge (reflectSpin (smoothBandOperator k p u)):=by
  rw [←bridge_smoothBand]
  unfold smoothBandOperator
  by_cases h:p=0
  · have hR:reflMom p=0:=(reflMom_zero_iff p).mpr h
    rw [if_pos hR,if_pos h,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply]
    rw [show reflectSpin (0:Spin)=0 from SCLM.map_zero]
  · have hR:reflMom p≠0:=fun h'=>h ((reflMom_zero_iff p).mp h')
    rw [if_neg hR,if_neg h,smoothBandWidth_reflect,reflected_graphOverlap]

end
end XuGap.NativeReflectedBandSpin947
#print axioms XuGap.NativeReflectedBandSpin947.graphEnergy_reflect
#print axioms XuGap.NativeReflectedBandSpin947.reflected_slash
#print axioms XuGap.NativeReflectedBandSpin947.reflected_graphOverlap
#print axioms XuGap.NativeReflectedBandSpin947.reflMom_zero_iff
#print axioms XuGap.NativeReflectedBandSpin947.reflected_donorBand
