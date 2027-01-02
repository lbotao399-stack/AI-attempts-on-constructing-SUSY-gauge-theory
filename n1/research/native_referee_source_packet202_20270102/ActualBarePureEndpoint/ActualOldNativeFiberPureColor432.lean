import ActualOldNativeFlatColorLift432
import ActualOldNativeBareCappedPowerGaugeBlock432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
def actualOldNativeFiberColorBlock432 (A:Matrix ActualOldNativeBareFiber432 ActualOldNativeBareFiber432 ℂ)(s t:Fin 4):Mat3 :=
  fun c d=> A (s,c) (t,d)

theorem actualOldNativeFiberGaugeColorLeft432(g:Site n→SU2)(x:Site n)
    (A:Matrix ActualOldNativeBareFiber432 ActualOldNativeBareFiber432 ℂ)(s t:Fin 4):
    actualOldNativeFiberColorBlock432 (actualOldNativeBareFiberGauge432 g x*A) s t =
      adMatrix (g x)*actualOldNativeFiberColorBlock432 A s t := by
  ext c d
  simp only [actualOldNativeFiberColorBlock432,Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp only [actualOldNativeBareFiberGauge432,actualOldNativeBareSiteBlock432,groupMatrix_apply,true_and]
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem actualOldNativeFiberGaugeColorRight432(g:Site n→SU2)(x:Site n)
    (A:Matrix ActualOldNativeBareFiber432 ActualOldNativeBareFiber432 ℂ)(s t:Fin 4):
    actualOldNativeFiberColorBlock432 (A*actualOldNativeBareFiberGauge432 g x) s t =
      actualOldNativeFiberColorBlock432 A s t*adMatrix (g x) := by
  ext c d
  simp only [actualOldNativeFiberColorBlock432,Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  simp only [actualOldNativeBareFiberGauge432,actualOldNativeBareSiteBlock432,groupMatrix_apply,true_and]
  simp only [mul_ite,mul_zero]
  rw [Finset.sum_eq_single t]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem actualOldNativeFiberFlatColorBlock432(A:ActualOldNativeFlatSpinOp432 n)(x y:Site n)(s t:Fin 4):
    actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 (actualOldNativeFlatColorLift432 A) x y) s t =
      A (x,s) (y,t) • (1:Mat3) := by
  ext c d
  by_cases h:c=d <;> simp [actualOldNativeFiberColorBlock432,actualOldNativeBareSiteBlock432,actualOldNativeFlatColorLift432,Matrix.one_apply,h]

theorem actualOldNativeFiberPureColor432(g:Site n→SU2)(A:ActualOldNativeFlatSpinOp432 n)(x y:Site n)(s t:Fin 4):
    actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 (physicalGaugeConj n g (actualOldNativeFlatColorLift432 A)) x y) s t =
      A (x,s) (y,t) • adMatrix (g x*(g y)⁻¹) :=by
  rw [actualOldNativeBareFiberGaugeConj432,←actualOldNativeBareFiberGaugeInverse432,
    actualOldNativeFiberGaugeColorRight432,actualOldNativeFiberGaugeColorLeft432,
    actualOldNativeFiberFlatColorBlock432,mul_smul_comm,smul_mul_assoc,mul_one,adjoint_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFiberPureColor432
