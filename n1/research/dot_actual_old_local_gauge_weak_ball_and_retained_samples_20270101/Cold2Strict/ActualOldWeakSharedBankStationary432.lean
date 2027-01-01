import ActualOldWeakSharedBankSiteTable432
import ActualOldFrameOrderedSmoothRead432

/-! Literal original shared protected site table population on
actual selected local weak sites, same common geometry and
sample labels. Outside the genuine selected site roster the
original table entries remain unchanged. No global weak field
or independent stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
set_option maxHeartbeats 400000
set_option profiler true
set_option maxRecDepth 6000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (U:Config N.val)(S:Finset (Site M.val))(g:Site M.val→Site N.val→SU2)
variable (ε:ℝ)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)
local notation "Ug" y=>actualOldJetGaugeField432 (g y) U


variable (B:ActualOldWeakSharedWitnessBank432 N M L J T0 hL hNM U S g ε)

local notation "T" => actualOldWeakSharedBankSiteTable432 N M L J T0 hL hNM U S g ε B

theorem actualOldWeakSharedBankStationary432(y:Site M.val)(hy:y∈S):
    actualFrameY U (W y) 0 ((T).z y)=0:=by
  have hz:actualOldFrameInputGauge432 (g y) (0:ActualFrameInput N.val)=0:=by
    funext p
    simp [actualOldFrameInputGauge432,actualOldRootColorRotate432]
  have hh:=actualOldOriginalFrameYGauge432 (g y) U 0 (W y) ((T).z y)
    (fun i=>actualOrderedRouteEndpoint (root y) (T0.order y) (T0.lift i))
    (fun i j o=>actualOrderedRelativeEndpoint (root y) o (T0.lift i) (T0.lift j))
    (actualOldFrameObjectiveFrameDiff432 (Ug y) (W y) _ _)
  rw [hz] at hh
  change actualFrameY (Ug y) (W y) 0 (actualOldFrameLogGauge432 (g y (root y)) ((T).z y))=
    actualOldFrameLogGauge432 (g y (root y)) (actualFrameY U (W y) 0 ((T).z y)) at hh
  rw [actualOldWeakSharedBankSiteGaugeRead432 N M L J T0 hL hNM U S g ε B y hy] at hh
  have hs:actualFrameY (Ug y) (W y) 0
      (((B.witness y hy).z))=0:=
    (B.witness y hy).stationary
  rw [hs] at hh
  have hback:=congrArg (actualOldFrameLogGauge432 (I:=I) ((g y (root y))⁻¹)) hh
  have h0:actualOldFrameLogGauge432 ((g y (root y))⁻¹) (0:FrameVec I)=0:=by
    funext p
    simp [actualOldFrameLogGauge432,actualOldRootColorRotate432]
  change actualOldFrameLogGauge432 ((g y (root y))⁻¹) 0=
    actualOldFrameLogGauge432 ((g y (root y))⁻¹)
      (actualOldFrameLogGauge432 (g y (root y)) (actualFrameY U (W y) 0 ((T).z y))) at hback
  have hcancel:=actualOldFrameLogGaugeInverse432 ((g y (root y))⁻¹) (actualFrameY U (W y) 0 ((T).z y))
  rw [inv_inv] at hcancel
  rw [h0,hcancel] at hback
  exact hback.symm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldWeakSharedBankStationary432
