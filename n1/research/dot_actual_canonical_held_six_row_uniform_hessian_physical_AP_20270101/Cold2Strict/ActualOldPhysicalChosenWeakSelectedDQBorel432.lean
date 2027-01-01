import ActualOldPhysicalBorelSharedDQBorel432
import ActualOldPhysicalChosenWeakPredictorNonzero432

/-! Actual selected DQ with the same Borel compact-minimizing shared
site table. Its nonzero predictor is received from original true
weak physical read witnesses; the existence of comparison gauges
is pointwise, not a measurable selection problem. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
attribute [local instance] Classical.propDecidable
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "D" => fun U b=>actualFirstSharedSiteBondRecord432 N M L J
  (actualOldPhysicalBorelSharedTable432 N M L J T0 hL hNM U) hL hNM b
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)

theorem actualOldPhysicalChosenWeakSelectedDQBorel432(b:Link M.val)(q:ActualOldDirectCol432 N)(a:Fin 3)
    (S:Set (Config N.val))(hS:MeasurableSet S)
    (hWeak:∀U∈S,Nonempty (ActualOldChosenSharedWeakBond432 N M L J T0 hL hNM U b)):
    Measurable (fun U=>if U∈S then actualOldDirectReferenceDQValue432 N U ((D) U b) a q else 0):=by
  apply actualOldPhysicalChosenSharedDQBorel432 N M L J T0 hL hNM b q a S hS
  intro U hU
  obtain ⟨R⟩:=hWeak U hU
  exact actualOldPhysicalChosenSharedWeakPredictorNonzero432 N M L J T0 hL hNM U b R
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalChosenWeakSelectedDQBorel432
