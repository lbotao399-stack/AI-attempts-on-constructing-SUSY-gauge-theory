import ActualOldLocalTreeRootedGapCoreRebound432
import ActualFirstRecordRootedBondReadBoundRebound432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
variable (A:Cochain N.val)(φ:Site N.val→ℝ)(δ:ℝ)(hδ:0≤δ)
variable (hTree:∀e,actualOldPhysicalForestMask432 L hL hNM tag e=true→A e=0)
local notation "B" => A-gradient φ
include hδ hTree

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
variable (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)

/-- True crossing edge comparison with its OWN original physical
rooted predictor linear value: retain all pair and sampled read
arguments, same actual tree roots and centered derivative. -/
theorem actualOldCrossingEdgeRootedAxialBound432(e:Link N.val)
    (hRootL:D.rootL=(actualOldNativeCenteredRoot432 L hL hNM e.1))(hRootR:D.rootR=(actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))
    (hLocal:|B e|≤δ)
    (hLread:∀f∈actualRouteReads ((actualOldNativeCenteredRoot432 L hL hNM e.1)) ((actualOldNativeTreeRoute432 L tag e.1)),|B f|≤δ)
    (hRread:∀f∈actualRouteReads ((actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))) ((actualOldNativeTreeRoute432 L tag (advance e.1 e.2))),|B f|≤δ)
    (hQread:∀f∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis,|B f|≤δ):
    |A e-actualFirstRecordRootedBondLinear432 D A|≤
      (1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*δ:=by
  have hl:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree e.1 hLread
  have hr:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree
      (advance e.1 e.2) hRread
  have hQ:=actualFirstRecordRootedBondReadBound432 hL D B δ hδ hQread
  have hsub:actualFirstRecordRootedBondLinear432 D B=
      actualFirstRecordRootedBondLinear432 D A-
      actualFirstRecordRootedBondLinear432 D (gradient φ):=by
    unfold actualFirstRecordRootedBondLinear432
    exact actualRootedBond_sub432 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [actualFirstRecordRootedBondGradient432 hL D φ,hRootL,hRootR] at hsub
  have he:A e-actualFirstRecordRootedBondLinear432 D A=
      B e-actualFirstRecordRootedBondLinear432 D B+
      (φ (advance e.1 e.2)-φ ((actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))))-(φ e.1-φ ((actualOldNativeCenteredRoot432 L hL hNM e.1))):=by
    rw [hsub]
    simp only [Pi.sub_apply,gradient]
    ring
  rw [he]
  calc
    _≤|B e-actualFirstRecordRootedBondLinear432 D B+
      (φ (advance e.1 e.2)-φ ((actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))))|+|φ e.1-φ ((actualOldNativeCenteredRoot432 L hL hNM e.1))|:=abs_sub _ _
    _≤(|B e-actualFirstRecordRootedBondLinear432 D B|+
      |φ (advance e.1 e.2)-φ ((actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)))|)+|φ e.1-φ ((actualOldNativeCenteredRoot432 L hL hNM e.1))|:=
      add_le_add_left (abs_add_le _ _) _
    _≤((δ+(4*(actualFirstRecordPairMax432 D:ℝ)+L)*δ)+(4*(L-1):ℕ)*δ)+(4*(L-1):ℕ)*δ:=
      add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add hLocal hQ)) hr) hl
    _=_:=by ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldCrossingEdgeRootedAxialBound432
