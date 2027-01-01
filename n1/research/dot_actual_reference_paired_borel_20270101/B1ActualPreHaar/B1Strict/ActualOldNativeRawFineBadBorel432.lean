import ActualOldNativeOwnerProfileHaarFactorSplit432
import ActualOldNativeHeldProfileRegistration432
import ActualOldNativeSectorProductBorel432
/-! Exact original five raw pre-Haar profile factors are Borel.
Fine/noise use actual registered group reads; actual input Bad uses
the true finite plaquette vertices and strict chord threshold;
coverage/active are fixed roster flags; raw angle is the actual
compact relative group read. No fictitious profile bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851
 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFrameRowMinimizer851
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance b1RawFineBadN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawFineBadM:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeRawFineBadBorel432(t:ℝ)(x:Site N.val):
    MeasurableSet {U:Config N.val|actualOldNativeFineBad432 U t x=true}:=by
  classical
  have he:{U:Config N.val|actualOldNativeFineBad432 U t x=true}=
    ⋃p:RegisteredFace N.val,{U:Config N.val|x∈actualOldNativeFineFlagVertices432 p∧
       t<chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))}:=by
    ext U
    simp [actualOldNativeFineBad432]
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  by_cases hp:x∈actualOldNativeFineFlagVertices432 p
  · simp only [hp,true_and]
    have hP:Measurable (fun U:Config N.val=>plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)):=by
      unfold plaquetteGroup
      have hr:∀e:Link N.val,Measurable (fun U:Config N.val=>U e):=fun e=>measurable_pi_apply e
      exact (((hr _).mul (hr _)).mul ((hr _).inv)).mul ((hr _).inv)
    exact measurableSet_lt measurable_const (actualOldCompactChordContinuous432.measurable.comp hP)
  · simp [hp]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFineBadBorel432
