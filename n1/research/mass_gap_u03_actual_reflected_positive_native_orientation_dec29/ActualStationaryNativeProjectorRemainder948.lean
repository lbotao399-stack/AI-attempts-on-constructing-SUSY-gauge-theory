import XuGap.ActualStationaryNativeSignDefect948
import XuGap.ActualStationaryNativeSignSplit948
import XuGap.ActualStationaryCurvedGramError948

/-! Same actual native occupied projector has exact degree-two
polynomial plus cubic sign-tail, with original native path defect.
This removes a separately assumed native occupied jet supplier. -/
noncomputable section
namespace XuGap.ActualStationaryNativeProjectorRemainder948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeQColor
open XuGap.ActualStationaryNativeProjectorSource948 XuGap.ActualStationaryNativeSignDefect948
open XuGap.ActualStationaryNativeSignTail948 XuGap.ActualStationaryNativeSignSplit948
open XuGap.ActualStationaryWeightedGramProduct948 XuGap.ActualStationaryCurvedGramError948
variable {n:ℕ} [NeZero n]

def projectorPoly (B:Matrix (FullIndex n) (FullIndex n) ℂ) :=
  (1/2:ℂ) • (1-B*(1+(-1/2:ℂ)•(B*B-1)+(3/8:ℂ)•((B*B-1)^2)))

theorem bound_scale {I:Type*} [Fintype I] (w:I→I→ℝ)
    (A:Matrix I I ℂ) (C:ℝ) (c:ℂ) (hA:bound w A C):bound w (c•A) (‖c‖*C) := by
  have h(i j:I):cost w (c•A) i j=‖c‖*cost w A i j:=by
    unfold cost
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
    ring
  constructor
  · intro i
    simp_rw [h]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.1 i) (norm_nonneg _)
  · intro j
    simp_rw [h]
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA.2 j) (norm_nonneg _)

theorem actual_native_remainder (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1):
    let B:=signSource k A
    let E:=B*B-1
    occupiedNative k A=projectorPoly B+(-1/2:ℂ)•(B*tail E 3) ∧
    bound (fullWeight n) (occupiedNative k A-projectorPoly B)
      (6*nativeMoment 0*((loss δ)^3/(1-loss δ))) := by
  let B:=signSource k A
  let E:=B*B-1
  let q:=loss δ
  have hw(i j:FullIndex n):1≤fullWeight n i j:=torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1
  have hdiag(i:FullIndex n):fullWeight n i i=1:=torusWeight_diagonal n nativeRate i.1
  have ht(i j k:FullIndex n):fullWeight n i k≤fullWeight n i j*fullWeight n j k:=
    torusWeight_triangle n nativeRate nativeRate_nonneg i.1 j.1 k.1
  have he:bound (fullWeight n) E q:=native_weighted_defect k A δ hδ h
  have hs:=tail_entry_summable (fullWeight n) hw hdiag ht E q (loss_nonneg hδ) hq he 1
  have hsplit:=actual_binomial_two E hs
  have hEq:occupiedNative k A=projectorPoly B+(-1/2:ℂ)•(B*tail E 3):=by
    rw [native_occupied_exact_series k A δ hδ h hq]
    change 1-(1/2:ℂ)•(1+B*(1+XuGap.ActualMagneticWeightedSign.weightedSignTail E))=_
    rw [hsplit]
    let C:Matrix (FullIndex n) (FullIndex n) ℂ :=1+(-1/2:ℂ)•E+(3/8:ℂ)•E^2
    have hCe:1+((-1/2:ℂ)•E+(3/8:ℂ)•E^2+tail E 3)=C+tail E 3:=by unfold C; abel
    rw [hCe,mul_add]
    change 1-(1/2:ℂ)•(1+(B*C+B*tail E 3))=
      (1/2:ℂ)•(1-B*C)+(-1/2:ℂ)•(B*tail E 3)
    module
  have hT:=tail_bound (fullWeight n) hw hdiag ht E q (loss_nonneg hδ) hq he 3
  have hB:=native_weighted_source k A
  have hM:=matrix_bound_mul (fullWeight n) (fun i j=>by linarith [hw i j]) ht B (tail E 3)
    (12*nativeMoment 0) (q^3/(1-q)) (mul_nonneg (by norm_num) (nativeMoment_nonneg 0))
    (by exact div_nonneg (pow_nonneg (loss_nonneg hδ) _) (by linarith)) hB hT
  have hS:=bound_scale (fullWeight n) _ _ (-1/2:ℂ) hM
  refine ⟨hEq,?_⟩
  rw [hEq,add_sub_cancel_left]
  have hn:‖(-1/2:ℂ)‖=(1/2:ℝ):=by rw [norm_div,norm_neg]; norm_num
  rw [hn] at hS
  convert hS using 1; unfold q; ring

end XuGap.ActualStationaryNativeProjectorRemainder948
end
#print axioms XuGap.ActualStationaryNativeProjectorRemainder948.bound_scale
#print axioms XuGap.ActualStationaryNativeProjectorRemainder948.actual_native_remainder
