import ActualOldNativeDirectProtectedColorLinear432
import ActualOldNativeDirectFrameInputGaugeExpansion432
/-! Exact color derivative applied to gauge-rotated original one-link
coordinate, via same actual nonzero normalized connector and linearity. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldNativeProtectedColorLinearExpansion432(g:Site N.val→SU2)(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)(k:Fin 3)
    (hn:actualOldDirectReferencePredictorMatrix432 N U D≠0):
    actualOldDirectProtectedColor432 N U D (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) k=
      ∑j:Fin 3,adjColor (g q.1.1) j q.2*actualOldDirectReferenceDQValue432 N U D k (q.1,j):=by
  rw [←actualOldNativeProtectedColorLinearEq432 N U D _ k hn,actualOldNativeDirectFrameInputGaugeExpansion432,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,actualOldNativeProtectedColorLinearEq432 N U D _ k hn,actualOldDirectProtectedUnitColor432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeProtectedColorLinearExpansion432
