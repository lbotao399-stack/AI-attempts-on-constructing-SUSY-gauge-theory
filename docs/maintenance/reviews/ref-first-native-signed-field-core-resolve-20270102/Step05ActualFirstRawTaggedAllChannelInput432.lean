import Step05ActualFirstRawTaggedNumericalInput432
import Step05ActualFirstSignedRawStrongSeedWitness432
import ActualOldOrdinarySignedNativeFieldCore432

/-! One actual physical raw U, actual compound copy Ubar, output
W and ONE physical selected Q from actual raw MID/tag tuple.
Every signed channel transports these same group fields, not
independent predictor evaluation. The H1 physical likelihood is
paid once at identity reference tags, never recomputed per h. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
variable (N M:ℕ+)(L J:ℕ)(cutN:Paper.Lattice N)(cutFine:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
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

def actualFirstRawTaggedAllChannelInput432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Paper.GaugeField(N*2))(W:Paper.GaugeField M)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ)
    (h:H):
    Input (n:=(N*2).val)(m:=M.val)(F:=RegisteredFace(N*2).val)
      (B:=RegisteredBond M.val)(C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M):=
  registeredFirstInput N M hard soft step v cutFine cutN
    (sourceConfig (N*2) cutFine (actualFirstSignedFinePullFieldAt432 N h (cutN+1) U))
    (sourceConfig (N*2) cutFine (actualFirstSignedFinePullFieldAt432 N h (cutN+1) Ubar))
    (actualOldOrdinarySignedNativeField432 M cutOut (sourceConfig M cutOut W) h)
    (actualOldOrdinarySignedNativeField432 M cutOut (NumQ U a b hδ) h) R

theorem actualFirstRawTaggedAllChannelRegisteredShape432
    (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)(U Ubar:Paper.GaugeField(N*2))(W:Paper.GaugeField M)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(R:ℕ):
    let X:=actualFirstRawTaggedAllChannelInput432 N M L J cutN cutFine cutOut T hL hNM
      axialDecode member decode δF δQ Cn hard soft step v U Ubar W a b hδ R
    (∀h q,(X h).fx q=q.1 ∧ (X h).fμ q=orderedFaceAxis q.2 0 ∧
      (X h).fν q=orderedFaceAxis q.2 1) ∧
    (∀h q,(X h).cx q=q.1 ∧ (X h).cμ q=orderedFaceAxis q.2 0 ∧
      (X h).cν q=orderedFaceAxis q.2 1) ∧
    (∀h b,(X h).bond b=b):=by
  intro X
  exact ⟨fun _ _=>⟨rfl,rfl,rfl⟩,fun _ _=>⟨rfl,rfl,rfl⟩,fun _ _=>rfl⟩

/-- True signed Q value is same selected physical Q, in the
negative case literal inverse at the mapped positive label. -/
theorem actualFirstRawTaggedSignedQRead432
    (U:Paper.GaugeField(N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)
    (h:H)(e:RegisteredBond M.val):
    actualOldOrdinarySignedNativeField432 M cutOut (NumQ U a b hδ) h e=
      if h.2 e.2 then (NumQ U a b hδ) (actualOldOrdinarySignedNativeStored432 cutOut h e)
      else ((NumQ U a b hδ) (actualOldOrdinarySignedNativeStored432 cutOut h e))⁻¹:=by
  unfold actualOldOrdinarySignedNativeField432
  by_cases hs:h.2 e.2 <;>
    simp [hs,sourceConfig,actualFirstSignedMidPullFieldAt432,
      actualOldOrdinarySignedNativeStored432,actualNativeFieldToPaper_reindex]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTaggedAllChannelRegisteredShape432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawTaggedSignedQRead432
