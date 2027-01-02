import ActualNativeFirstPhysicalProductWavePrice432
import ActualNativeShapeWeightedPriceCompare432
import ActualNativePhysicalRateComposition432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {m:ℕ}[NeZero m]{I J Read:Type}
variable {A B:ActualCountableColorPath I J Read}{f:I→NativeSite m}{g:J→NativeSite m}
    {s:Read→NativeSite m}{a:ℝ}
theorem actualNativeWaveStrongEntryBudget432
    (u:ActualNativePhysicalPathReach432 A f g s a)(v:ActualNativePhysicalPathReach432 B f g s a)
    (h:ActualOldNativeFixedCountableShape432 A B)(ha:0<a)(ν:ℝ)(z:ℂ)(hz:‖z‖≤1)
    (hD:ActualNativeWaveDegree432 h (Complex.exp (z/2)) 2)(b:ℝ≥0∞)
    (hB:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualNativePhysicalStrongWeight432 v ν) (fun i j p c d=>‖B.coeff i j p c d‖)) b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualNativePhysicalStrongWeight432 u ν)
      (fun i j p c d=>‖A.coeff i j p c d-B.coeff i j (h.shape i j p) c d‖))
      (ENNReal.ofReal (2*‖z‖)*b):=by
  apply actualNativeShapeWeightedPriceCompare432
    (actualNativePhysicalStrongWeight432 u ν) (actualNativePhysicalStrongWeight432 v ν) h.shape
    (fun i j p c d=>‖A.coeff i j p c d-B.coeff i j (h.shape i j p) c d‖)
    (fun i j p c d=>‖B.coeff i j p c d‖)
    (fun _ _ _ _ _=>norm_nonneg _) (fun _ _ _ _ _=>norm_nonneg _) (2*‖z‖) (by positivity) b hB
  intro i j p c d
  have hl:=actualNativePhysicalReachLengthEq432 u v h ha i j p
  have hw:=h.sameWeight i j p
  change A.weight i j p*Real.exp (ν*(u.len i j p:ℝ))*‖A.coeff i j p c d-B.coeff i j (h.shape i j p) c d‖≤
    (2*‖z‖)*(B.weight i j (h.shape i j p)*Real.exp (ν*(v.len i j (h.shape i j p):ℝ))*‖B.coeff i j (h.shape i j p) c d‖)
  rw [hl,hw]
  calc
    _≤(B.weight i j (h.shape i j p)*Real.exp (ν*(v.len i j (h.shape i j p):ℝ)))*(2*‖z‖*‖B.coeff i j (h.shape i j p) c d‖):=
      mul_le_mul_of_nonneg_left (hD.entryPrice hz i j p c d) (mul_nonneg (B.weight_nonneg _ _ _) (Real.exp_nonneg _))
    _=_:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeWaveStrongEntryBudget432
