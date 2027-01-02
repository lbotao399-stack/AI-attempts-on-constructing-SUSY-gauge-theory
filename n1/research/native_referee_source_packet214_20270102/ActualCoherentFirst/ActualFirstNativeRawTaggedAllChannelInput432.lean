import ActualFirstPhysicalRowMatrixRegistrationReentry432
import ActualFirstNativeRawTaggedNoiseRead432
/-! Literal original first all H signed raw input bank, with one actual
positive Q from the same shared first protected site table and tags.
Same actual raw U, copied Ubar and coarse W; every signed channel
uses their true signed physical pullback. No reselected Q per H. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+)(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)
variable (v:ActualPhysicalRowScalars)
variable (U Ubar:Paper.GaugeField (N*2))(W:Paper.GaugeField M)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ)
local notation "Qphys" => actualFirstNativeRawTaggedNoise432 N M step hNM cutN T
  axialDecode member decode δF δQ Cn U a b hδ
def actualFirstNativeRawTaggedAllChannelInput432(h:ActualFirstSignedChannel432):
    @XuGap.ActualPhysicalRowPriceBinding851.Input (RegisteredFace (N*2).val)
      (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredFirstComplement N M) (N*2).val M.val :=
  registeredFirstInput N M hard soft step v cutF cutN
    (sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) U))
    (sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) Ubar))
    (actualOldNativeSignedPhysicalField432 h (sourceConfig M cutOut W))
    (actualOldNativeSignedPhysicalField432 h Qphys) R
local notation "Xh" =>actualFirstNativeRawTaggedAllChannelInput432 N M step hNM cutF cutN cutOut T
  axialDecode member decode δF δQ Cn hard soft v U Ubar W a b hδ R
theorem actualFirstNativeRawTaggedAllChannelShape432(h:ActualFirstSignedChannel432):
    (∀q,(Xh h).fx q=q.1∧(Xh h).fμ q=orderedFaceAxis q.2 0∧(Xh h).fν q=orderedFaceAxis q.2 1)∧
    (∀q,(Xh h).cx q=q.1∧(Xh h).cμ q=orderedFaceAxis q.2 0∧(Xh h).cν q=orderedFaceAxis q.2 1)∧
    (∀q,(Xh h).bond q=q)∧
    ((Xh h).Q=actualOldNativeSignedPhysicalField432 h Qphys):=by
  exact ⟨fun _=>⟨rfl,rfl,rfl⟩,fun _=>⟨rfl,rfl,rfl⟩,fun _=>rfl,rfl⟩
theorem actualFirstNativeRawTaggedAllChannelM432(h:ActualFirstSignedChannel432):
    (Xh h).M=actualFirstNativeRegisteredM432 N M step.L step.hL cutF cutN R
      (actualFirstNativeRegisteredMfSymbol432 hard soft step)
      (actualFirstNativeRegisteredMnSymbol432 hard soft step)
      (sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) Ubar))
      (actualOldNativeSignedPhysicalField432 h (sourceConfig M cutOut W)):=by
  exact (actualFirstNativeRegisteredMReentry432 N M hard soft step v cutF cutN
    (sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) U))
    (sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) Ubar))
    (actualOldNativeSignedPhysicalField432 h (sourceConfig M cutOut W))
    (actualOldNativeSignedPhysicalField432 h Qphys) R).symm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedAllChannelShape432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedAllChannelM432
