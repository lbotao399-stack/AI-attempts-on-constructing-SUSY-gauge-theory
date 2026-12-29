import XuGap.ActualStationaryAPSpinCocycle948
import XuGap.ActualNativePhysicalSignPath
import Mathlib.Tactic

/-! Actual AP spin multiplier on the SAME native reflected gauge
transport. Each ordered path and coordinate-average receives the
true endpoint winding sign. No new gauge field is chosen. -/
noncomputable section
namespace XuGap.ActualStationaryAPNativePath948
open scoped BigOperators Matrix
open Matrix
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualStationaryAPSpinCocycle948
variable {n:ℕ} [NeZero n]

def apU (ap:Fin 4→Bool) (U:Site n→Step → ColorMat):Site n→Step → ColorMat:=
  fun x a=>apSign ap x (stepVector a) • U x a

theorem ap_path (ap:Fin 4→Bool) (U:Site n→Step → ColorMat)
    (x:Site n) (l:List Step):
    matrixGridPath n (apU ap U) x l=apSign ap x (displacement stepVector l) • matrixGridPath n U x l:=by
  induction l generalizing x with
  | nil=>simp [matrixGridPath,displacement,apSign_zero]
  | cons a l ih=>
    simp only [matrixGridPath,apU,ih,displacement,smul_mul_smul_comm,smul_smul,List.map_cons,List.sum_cons,apSign_add]

theorem ap_order (ap:Fin 4→Bool) (U:Site n→Step → ColorMat) (x:Site n) (r:Index):
    matrixOrderTransport n (apU ap U) x r=apSign ap x r • matrixOrderTransport n U x r:=by
  unfold matrixOrderTransport
  simp_rw [ap_path,orderWord_displacement,←Finset.smul_sum,smul_smul]
  rw [mul_comm (1/24:ℂ)]

theorem ap_physical_order (ap:Fin 4→Bool) (U:Site n→Step → ColorMat) (x:Site n) (r:Index):
    physicalOrderTransport n (apU ap U) x r=apSign ap x r • physicalOrderTransport n U x r:=by
  rw [physicalOrderTransport_color,physicalOrderTransport_color,ap_order]
  exact colorLiftLM.map_smul _ _

omit [NeZero n] in
theorem apSign_sq (ap:Fin 4→Bool) (x:Site n) (r:Index):
    apSign ap x r*apSign ap x r=1:=by
  unfold apSign
  rw [←zpow_add₀ (by norm_num:(-1:ℂ)≠0),←two_mul,_root_.zpow_mul]
  norm_num

omit [NeZero n] in
theorem apSign_cases (ap:Fin 4→Bool) (x:Site n) (r:Index):
    apSign ap x r=1 ∨ apSign ap x r= -1:=by
  have h:(apSign ap x r-1)*(apSign ap x r+1)=0:=by
    linear_combination apSign_sq ap x r
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

omit [NeZero n] in
theorem apSign_smul_norm (ap:Fin 4→Bool) (x:Site n) (r:Index) (T:COp):
    ‖apSign ap x r • T‖=‖T‖:=by
  rcases apSign_cases ap x r with h|h
  · rw [h,one_smul]
  · rw [h,show (-1:ℂ) • T = -T from neg_one_smul ℂ T,norm_neg]

omit [NeZero n] in
theorem apU_norm (ap:Fin 4→Bool) (U:Site n→Step → ColorMat)
    (h:∀ x a,‖(colorLift (U x a):COp)‖≤1):
    ∀ x a,‖(colorLift (apU ap U x a):COp)‖≤1:=by
  intro x a
  have he:colorLift (apU ap U x a)=apSign ap x (stepVector a) • colorLift (U x a):=
    colorLiftLM.map_smul _ _
  rw [he,apSign_smul_norm]
  exact h x a

theorem ap_concat_norm (ap:Fin 4→Bool) (U:Site n→Step → ColorMat) (x:Site n) (r s:Index):
    ‖physicalOrderTransport n (apU ap U) x r*physicalOrderTransport n (apU ap U) (torusShift n x r) s-
      physicalOrderTransport n (apU ap U) x (r+s)‖=
    ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
      physicalOrderTransport n U x (r+s)‖:=by
  simp only [ap_physical_order,smul_mul_smul_comm,smul_smul,←apSign_add]
  let F:=physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s
  let G:=physicalOrderTransport n U x (r+s)
  change ‖apSign ap x (r+s) • F-apSign ap x (r+s) • G‖=‖F-G‖
  rcases apSign_cases ap x (r+s) with h|h
  · rw [h,one_smul,one_smul]
  · rw [h,show (-1:ℂ) • F = -F from neg_one_smul ℂ F,
      show (-1:ℂ) • G = -G from neg_one_smul ℂ G]
    have he : -F - -G = -(F-G) := by abel
    rw [he,norm_neg]

end XuGap.ActualStationaryAPNativePath948
end
#print axioms XuGap.ActualStationaryAPNativePath948.ap_path
#print axioms XuGap.ActualStationaryAPNativePath948.ap_order
#print axioms XuGap.ActualStationaryAPNativePath948.ap_physical_order
#print axioms XuGap.ActualStationaryAPNativePath948.apU_norm
#print axioms XuGap.ActualStationaryAPNativePath948.ap_concat_norm
