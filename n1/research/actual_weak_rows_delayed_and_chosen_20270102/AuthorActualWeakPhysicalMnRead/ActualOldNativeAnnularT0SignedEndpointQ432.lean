import ActualOldNativeAllChannelLiteralT0SignedPredictor432
import ActualOldNativeRawSuccessfulBondCompleteReadLocal432
import ActualOldNativeAffineSignedWeakGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948
set_option quotPrecheck false
noncomputable section
set_option maxHeartbeats 1500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h


local notation "Ts"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "Gh" h:arg=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (Ts h)
  (fun (_:Site M.val) (a:AA)=>a) (fun (_:Link M.val) (b:BB)=>b.val)
  (fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
local notation "G0"=>Gh actualOldNativeAffineIdentityChannel432

/-- True original physical stored bond endpoints under the spatial
signed channel: reverse uses the mapped actual successor as stored
tail, not the mapped origin. Therefore the two successful tag tests
at the physical stored bond supply the required signed site tests. -/
theorem actualOldNativeSignedT0SuccessfulEndpointSites432
    (U:Config N.val)(y:Site M.val)(i:Fin 4)
    (hs1:rawSiteOK432 G0 U (actualOldNativeAffineSignedStored432 h (y,i)).1)
    (hs2:rawSiteOK432 G0 U (advance (actualOldNativeAffineSignedStored432 h (y,i)).1
      (actualOldNativeAffineSignedStored432 h (y,i)).2)):
    ∀z∈({y,advance y i}:Finset (Site M.val)),rawSiteOK432 G0 U (actualOldNativeAffineSignedSite432 h z):=by
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · cases hh:h.2 i
    · simpa [actualOldNativeAffineSignedStored432,hh,advance_retreat] using hs2
    · simpa [actualOldNativeAffineSignedStored432,hh] using hs1
  · rw [actualOldNativeAffineSignedSiteAdvance432]
    cases hh:h.2 i
    · simpa [actualOldNativeAffineSignedStored432,hh] using hs1
    · simpa [actualOldNativeAffineSignedStored432,hh] using hs2

/-- Exact endpoint identity for the actual held Q from the local
inserted field. Only the actual local field is required to have
successful original masks. Complete literal unsigned stored-bond
reads transfer the true Q value to the actual held field, and literal
T0 signed covariance is used on the local field only. -/
theorem actualOldNativeAnnularT0SignedEndpointQ432
    (Uloc Uheld:Config N.val)(a a':Site M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (y:Site M.val)(i:Fin 4)(hOdd:step.L%2=1)
    (hs:let e:=actualOldNativeAffineSignedStored432 h (y,i)
      rawSiteOK432 G0 Uloc e.1∧rawSiteOK432 G0 Uloc (advance e.1 e.2)∧rawBondOK432 G0 Uloc a e)
    (hRead:∀l∈actualOldNativeRawGoodBondReads432 G0 (actualOldNativeAffineSignedStored432 h (y,i)),Uloc l=Uheld l):
    rawPredictor432 (Gh h) (actualOldNativeAffineSignedField432 Uloc h) a' b' hδQ (y,i)=
      actualOldNativeAffineSignedField432 (rawPredictor432 G0 Uheld a b hδQ) h (y,i):=by
  let e:=actualOldNativeAffineSignedStored432 h (y,i)
  have hSite:=actualOldNativeSignedT0SuccessfulEndpointSites432 (hNM:=hNM) order δF δQ Cn h Uloc y i hs.1 hs.2.1
  have hQ:=actualOldNativeAllChannelLiteralT0SignedPredictor432 (hNM:=hNM) order δF δQ Cn h
    Uloc a a' b b' hδQ hδF hF y i hOdd hSite hs.2.2
  dsimp only at hQ
  rw [hQ]
  have he:=actualOldNativeRawSuccessfulBondCompleteReadLocal432 G0 Uloc Uheld a b hδQ e hs hRead
  unfold actualOldNativeAffineSignedField432
  rw [he]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedT0SuccessfulEndpointSites432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularT0SignedEndpointQ432
