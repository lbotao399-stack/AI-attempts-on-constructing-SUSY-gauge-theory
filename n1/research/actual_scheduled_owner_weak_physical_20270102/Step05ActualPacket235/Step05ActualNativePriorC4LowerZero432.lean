import Step05ActualNativePriorCoefficientRadial432
import Step05ActualNativePriorBankDerivativeRadial432
import Step05ActualNativeSignedPriorDerivativeRadial432

/-! Original four-leaf inherited bank has no degree-three coefficient.
Use its literal ordered convolution with all actual transported curvature
constant terms zero, then actual signed prior radial analytic receipt. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators NNReal Matrix.Norms.L2Operator
def rawTopNativeConvRead432(a b:ℕ→ℝ)(k:ℕ):ℝ:=∑i∈Finset.range (k+1),a i*b (k-i)

theorem rawTopNativeConvFourThree432(a b c d:ℕ→ℝ)(ha:a 0=0)(hb:b 0=0)(hc:c 0=0)(hd:d 0=0):
    rawTopNativeConvRead432 (rawTopNativeConvRead432 (rawTopNativeConvRead432 a b) c) d 3=0:=by
  norm_num [rawTopNativeConvRead432,Finset.sum_range_succ,ha,hb,hc,hd]

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem rawTopNativeDirectC4CoefficientThreeZero432(A:RawTopPhysicalPotential432 N.val)
    (x:Site N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3):
    rawTopDirectC4Coefficient432 N A x z f c 3=0:=by
  change rawTopNativeConvRead432 (rawTopNativeConvRead432 (rawTopNativeConvRead432
    (rawTopDirectC4Leaf432 N A x z f c 0) (rawTopDirectC4Leaf432 N A x z f c 1))
      (rawTopDirectC4Leaf432 N A x z f c 2)) (rawTopDirectC4Leaf432 N A x z f c 3) 3=0
  exact rawTopNativeConvFourThree432 _ _ _ _
    (rawTopDirectC4LeafZero432 N A x z f c 0) (rawTopDirectC4LeafZero432 N A x z f c 1)
    (rawTopDirectC4LeafZero432 N A x z f c 2) (rawTopDirectC4LeafZero432 N A x z f c 3)

theorem rawTopNativeActualC4PriorThreeZero432(bank:RawTopDirectC4Bank432)(A:RawTopPhysicalPotential432 N.val)
    (B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC4PriorWeighted432 bank u):
    rawTopNormalizedTaylor432 (rawTopActualC4PriorValue432 N bank A) 3=0:=by
  rw [rawTopActualC4PriorTaylor432 N bank A B u r hB hr hu hA hBank 3]
  simp_rw [rawTopNativeDirectC4CoefficientThreeZero432,mul_zero,Finset.sum_const_zero,tsum_zero]
  simp

theorem rawTopNativeActualSignedC4PriorThreeZero432(bank:RawTopDirectC4Bank432)(A:RawTopPhysicalPotential432 N.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(B u:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hA:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)(hBank:rawTopActualC4PriorWeighted432 bank u):
    rawTopNormalizedTaylor432 (rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N bank) cut center A) 3=0:=by
  let A':=fun h:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut center h A
  have hA'(h:RawTopOrdinarySignedChannel432):∀l,‖rawTopPhysicalStoredMatrix432 (A' h) l‖≤B:=
    rawTopOriginalSignedStoredBound432 N A B hA cut center h
  rw [rawTopActualSignedPriorTaylor432 _ _ _ _ _ (fun h=>rawTopActualC4PriorAnalytic432 N bank (A' h)
    B u r hB hr hu (hA' h) hBank)]
  have hz(h:RawTopOrdinarySignedChannel432):rawTopNormalizedTaylor432 (rawTopActualC4PriorValue432 N bank (A' h)) 3=0:=
    rawTopNativeActualC4PriorThreeZero432 N bank _ B u r hB hr hu (hA' h) hBank
  change (∑h:RawTopOrdinarySignedChannel432,rawTopNormalizedTaylor432 (rawTopActualC4PriorValue432 N bank (A' h)) 3)/_=0
  simp [hz]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectC4CoefficientThreeZero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4PriorThreeZero432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC4PriorThreeZero432
