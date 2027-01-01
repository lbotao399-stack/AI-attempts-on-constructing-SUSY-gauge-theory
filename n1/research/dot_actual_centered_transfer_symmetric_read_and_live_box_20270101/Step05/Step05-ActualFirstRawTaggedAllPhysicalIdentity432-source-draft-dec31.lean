import Step05ActualFirstRawTaggedRegisteredIdentityClosure432
import Step05ActualFirstSignedIdentityBoxTransport432
import ActualOldSignedPhysicalFaceIncident432

/-! The actual original first all-channel raw tagged bank has
one physical output W and one physical Q; identity read and
signed reentry are literal original definitions. -/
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
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "NumQ" => actualFirstRawTaggedNoise432 N M L J cutN T hL hNM
  axialDecode member decode δF δQ Cn

theorem actualFirstRawTaggedAllPhysicalIdentity432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Config(N*2).val)(W:Config M.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ):
    let Q:=NumQ (actualNativeFieldToPaper (N*2) cutF U) a b hδ
    let X:=actualFirstRawTaggedAllChannelInput432 N M L J cutN cutF cutOut
      T hL hNM axialDecode member decode δF δQ Cn hard soft step v
      (actualNativeFieldToPaper (N*2) cutF U)
      (actualNativeFieldToPaper (N*2) cutF Ubar)
      (actualNativeFieldToPaper M cutOut W) a b hδ R
    (X idH)=registeredFirstInput N M hard soft step v cutF cutN U Ubar W Q R∧
      (∀h,(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)∧
      (∀h,(X h).Q=actualOldOrdinarySignedNativeField432 M cutOut (X idH).Q h):=by
  intro Q X
  have h0:(X idH)=registeredFirstInput N M hard soft step v cutF cutN U Ubar W Q R:=by
    unfold X actualFirstRawTaggedAllChannelInput432
    simp [actualFirstSignedFineIdentityPull432,actualNativeFieldToPaper_reindex,
      actualOldOrdinarySignedNativeFieldIdentity432,Q]
  refine ⟨h0,?_,?_⟩
  · intro h
    rw [h0]
    change actualOldOrdinarySignedNativeField432 M cutOut
      (sourceConfig M cutOut (actualNativeFieldToPaper M cutOut W)) h=
      actualOldOrdinarySignedNativeField432 M cutOut W h
    rw [actualNativeFieldToPaper_reindex]
  · intro h
    rw [h0]
    rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTaggedAllPhysicalIdentity432
