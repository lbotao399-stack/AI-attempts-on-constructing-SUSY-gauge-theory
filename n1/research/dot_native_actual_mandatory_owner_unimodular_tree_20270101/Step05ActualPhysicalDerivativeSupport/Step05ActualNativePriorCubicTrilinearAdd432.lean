import Step05ActualNativePriorCubicTrilinear432
import Step05ActualNativeFineLinear432

/-! Finite slot linearity of the actual inherited C3 trilinear
physical read. First curvature leaves are literal native curl at
transport endpoint. Absolute old3 bank gives every tsum split. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance priorCubicAddN : NeZero N.val:=⟨N.ne_zero⟩
local notation "V"=>RawTopPhysicalPotential432 N.val

theorem rawTopNativePriorCubicLeafAdd432(A B:V)(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(i:Fin 3):
    rawTopDirectC3Leaf432 N (A+B) x z f c i 1=
      rawTopDirectC3Leaf432 N A x z f c i 1+rawTopDirectC3Leaf432 N B x z f c i 1:=by
  unfold rawTopDirectC3Leaf432
  simp_rw [rawTopPhysicalCovFaceCoeffOne432]
  unfold curl
  simp only [Pi.add_apply]
  ring

theorem rawTopNativePriorCubicLeafScale432(s:ℝ)(A:V)(x:Site N.val)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(i:Fin 3):
    rawTopDirectC3Leaf432 N (s•A) x z f c i 1=s*rawTopDirectC3Leaf432 N A x z f c i 1:=by
  unfold rawTopDirectC3Leaf432
  simp_rw [rawTopPhysicalCovFaceCoeffOne432]
  unfold curl
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem rawTopNativePriorCubicCrossSummable432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))
    (A:Fin 3→V)(x:Site N.val):
    Summable (fun z:Fin 2→LiftVector=>∑f:Fin 3→HistTwo,∑c:Fin 3→Fin 3,
      bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1):=by
  have hs(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):Summable (fun z:Fin 2→LiftVector=>bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1):=by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs,abs_mul,Finset.abs_prod] using rawTopNativePriorCubicCrossAbs432 N bank hAbs A x f c
  have hs'(f:Fin 3→HistTwo):Summable (fun z:Fin 2→LiftVector=>∑c:Fin 3→Fin 3,bank z f c*∏i:Fin 3,rawTopDirectC3Leaf432 N (A i) x z f c i 1):=
    (hasSum_sum (s:=Finset.univ) (fun c _=>(hs f c).hasSum)).summable
  exact (hasSum_sum (s:=Finset.univ) (fun f _=>(hs' f).hasSum)).summable

theorem rawTopNativePriorCubicCrossAddSlot432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|))
    (A:Fin 3→V)(i:Fin 3)(U W:V):
    rawTopNativePriorCubicCross432 N bank (Function.update A i (U+W))=
      rawTopNativePriorCubicCross432 N bank (Function.update A i U)+
      rawTopNativePriorCubicCross432 N bank (Function.update A i W):=by
  unfold rawTopNativePriorCubicCross432
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [←(rawTopNativePriorCubicCrossSummable432 N bank hAbs (Function.update A i U) x).tsum_add
    (rawTopNativePriorCubicCrossSummable432 N bank hAbs (Function.update A i W) x)]
  apply tsum_congr
  intro z
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  fin_cases i <;> simp [Fin.prod_univ_three,Function.update,rawTopNativePriorCubicLeafAdd432] <;> ring

theorem rawTopNativePriorCubicCrossScaleSlot432(bank:RawTopDirectC3Bank432)
    (A:Fin 3→V)(i:Fin 3)(s:ℝ)(U:V):
    rawTopNativePriorCubicCross432 N bank (Function.update A i (s•U))=
      s*rawTopNativePriorCubicCross432 N bank (Function.update A i U):=by
  unfold rawTopNativePriorCubicCross432
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [←tsum_mul_left]
  apply tsum_congr
  intro z
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  fin_cases i <;> simp [Fin.prod_univ_three,Function.update,rawTopNativePriorCubicLeafScale432] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicCrossAddSlot432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicCrossScaleSlot432
