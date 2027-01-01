import ActualOldWeakSharedWitnessBank432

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

def actualOldWeakSharedBankSiteZ432(y:Site M.val):FrameVec I:=
  if hy:y∈S then
    actualOldFrameLogGauge432 ((g y (root y))⁻¹) (B.witness y hy).z
  else T0.z y

def actualOldWeakSharedBankSiteTable432:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I):=
  {T0 with z:=actualOldWeakSharedBankSiteZ432 N M L J T0 hL hNM U S g ε B}

local notation "T" => actualOldWeakSharedBankSiteTable432 N M L J T0 hL hNM U S g ε B

theorem actualOldWeakSharedBankSiteGaugeRead432(y:Site M.val)(hy:y∈S):
    actualOldFrameLogGauge432 (g y (root y)) ((T).z y)=(B.witness y hy).z:=by
  simp only [actualOldWeakSharedBankSiteTable432,actualOldWeakSharedBankSiteZ432,dif_pos hy,actualOldFrameLogGaugeInverse432]

theorem actualOldWeakSharedBankOutsideRead432(y:Site M.val)(hy:y∉S):
    ((T).z y)=T0.z y:=by
  simp only [actualOldWeakSharedBankSiteTable432,actualOldWeakSharedBankSiteZ432,dif_neg hy]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldWeakSharedBankSiteGaugeRead432
