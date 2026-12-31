import Step05ActualFirstRawTaggedAllChannelInput432
import Step05ActualFirstRegisteredLocalOwnerLiveFinePr432

/-! Exact identity-channel raw field registration for the actual
first all-signed tagged bank, with native chart physical U source.
One true selected predictor Q is carried as already constructed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)(L J:ℕ)(cutN:Paper.Lattice N)
  (cutF:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432

theorem actualFirstSignedFineIdentityPull432 (center:Paper.Lattice N)(U:Paper.GaugeField(N*2)):
    actualFirstSignedFinePullFieldAt432 N idH center U=U:=by
  funext e
  rcases e with ⟨x,j⟩
  simp [actualFirstSignedFinePullFieldAt432,actualFirstSignedFineStoredAt432,
    actualFirstSignedFineSiteAt432,actualFirstSignedSite432,actualFirstIdentityChannel432]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)

theorem actualFirstRawTaggedRegisteredIdentityClosure432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Config(N*2).val)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ):
    let X:=actualFirstRawTaggedAllChannelInput432 N M L J cutN cutF cutOut
      T hL hNM axialDecode member decode δF δQ Cn hard soft step v
      (actualNativeFieldToPaper (N*2) cutF U)
      (actualNativeFieldToPaper (N*2) cutF Ubar)
      (actualNativeFieldToPaper M cutOut W) a b hδ R
    (X idH).U=U∧(∀h,(X h).U=actualFirstRawSignedNativeField432 N cutF (cutN+1) h (X idH).U)∧
      (∀h,(X h).t=(X idH).t) :=by
  intro X
  have h0:(X idH).U=U:=by
    change sourceConfig (N*2) cutF
      (actualFirstSignedFinePullFieldAt432 N idH (cutN+1) (actualNativeFieldToPaper (N*2) cutF U))=U
    rw [actualFirstSignedFineIdentityPull432,actualNativeFieldToPaper_reindex]
  refine ⟨h0,?_,fun _=>rfl⟩
  intro h
  rw [h0]
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTaggedRegisteredIdentityClosure432
