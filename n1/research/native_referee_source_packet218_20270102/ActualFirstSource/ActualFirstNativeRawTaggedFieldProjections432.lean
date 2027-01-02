import ActualFirstNativeRawTaggedAllChannelInput432


/-! Literal original first all H signed raw input bank, with one actual
positive Q from the same shared first protected site table and tags.
Same actual raw U, copied Ubar and coarse W; every signed channel
uses their true signed physical pullback. No reselected Q per H. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualSixPhysicalRows851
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

local notation "Xh" =>actualFirstNativeRawTaggedAllChannelInput432 N M step hNM cutF cutN cutOut T axialDecode member decode
    δF δQ Cn hard soft v U Ubar W a b hδ R
local notation "Fell" =>actualFirstRegisteredFineEllSymbol432 hard
variable (h:ActualFirstSignedChannel432)


theorem actualFirstNativeRawTaggedUProj432:
    (Xh h).U=sourceConfig (N*2) cutF
      (actualFirstSignedFinePullFieldAt432 N h (cutN+1) U):=rfl

theorem actualFirstNativeRawTaggedQProj432:
    (Xh h).Q=actualOldNativeSignedPhysicalField432 h Qphys:=rfl

theorem actualFirstNativeRawTaggedCoarseProj432:
    (Xh h).V=actualOldNativeSignedPhysicalField432 h (sourceConfig M cutOut W):=rfl

theorem actualFirstNativeRawTaggedEllProj432:
    (Xh h).ell=actualOldNativeRegisteredFineEll432 Fell
      (sourceConfig (N*2) cutF (actualFirstSignedFinePullFieldAt432 N h (cutN+1) U)) R:=rfl

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedUProj432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedQProj432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedCoarseProj432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedEllProj432
