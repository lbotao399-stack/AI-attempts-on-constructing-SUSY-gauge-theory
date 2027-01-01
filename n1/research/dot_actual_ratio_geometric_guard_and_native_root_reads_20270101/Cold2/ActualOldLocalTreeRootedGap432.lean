import ActualOldLocalPatchAxialResidual432
import ActualOldRemotePhysicalFaceSelected432
import ActualFirstRecordRootedBondReadBound432

/-! Original OLD local tree-coordinate gap at one stored edge.
The generic native rooted predictor record D is evaluated directly
on this OLD raw N cochain; there is no hard-half composition. Actual
tree union, root paths and true pair/connector read support retained.
Local axial residual pointwise cap comes from the genuine lifted
rectangle edit receiver, not a global weak-link assumption. -/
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
local notation "root" x=>actualOldNativeCenteredRoot432 L hL hNM x
local notation "route" x=>actualOldNativeTreeRoute432 L tag x
local notation "tree"=>actualOldPhysicalForestMask432 L hL hNM tag
variable (A:Cochain N.val)(φ:Site N.val→ℝ)(δ:ℝ)(hδ:0≤δ)
variable (hTree:∀e,tree e=true→A e=0)
local notation "B" => A-gradient φ

theorem actualOldTreeAxialEndpointBound432(x:Site N.val)
    (hread:∀e∈actualRouteReads (root x) (route x),|B e|≤δ):
    |φ x-φ(root x)|≤(4*(L-1):ℕ)*δ:=by
  have hAread:∀e∈actualRouteReads (root x) (route x),|A e|≤0:=by
    intro e he
    have hm:tree e=true:=(actualOldPhysicalForestMask_mem432 L hL hNM tag e).2 ⟨x,he⟩
    simp [hTree e hm]
  have hAsum:=actualSumSigned_readBound432 A (root x) (route x) 0 (by norm_num) hAread
  have hzero:sumSigned A (root x) (route x)=0:=by simpa using hAsum
  have hb:=actualSumSigned_readBound432 B (root x) (route x) δ hδ hread
  rw [actualSumSigned_sub432,signed_gradient,hzero,actualOldNativeTreeRouteEnd432 L hL hNM tag x,
    zero_sub,abs_neg] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast actualOldNativeTreeRouteLen432 L hL tag x) hδ)

theorem actualOldInternalEdgeAxialBound432(e:Link N.val)
    (hParent:physicalParent (m:=M.val) L e.1=physicalParent L (advance e.1 e.2))
    (hLocal:|B e|≤δ)
    (hLread:∀f∈actualRouteReads (root e.1) (route e.1),|B f|≤δ)
    (hRread:∀f∈actualRouteReads (root (advance e.1 e.2)) (route (advance e.1 e.2)),|B f|≤δ):
    |A e|≤(1+2*(4*(L-1):ℕ))*δ:=by
  have hl:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree e.1 hLread
  have hr:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree
      (advance e.1 e.2) hRread
  have hroot:root e.1=root (advance e.1 e.2):=by
    unfold actualOldNativeCenteredRoot432
    rw [hParent]
  have he:A e=B e+(φ(advance e.1 e.2)-φ(root (advance e.1 e.2)))-
      (φ e.1-φ(root e.1)):=by
    rw [←hroot]
    simp only [Pi.sub_apply,gradient]
    ring
  rw [he]
  calc
    _≤|B e+(φ(advance e.1 e.2)-φ(root (advance e.1 e.2)))|+
      |φ e.1-φ(root e.1)|:=abs_sub _ _
    _≤(δ+(4*(L-1):ℕ)*δ)+(4*(L-1):ℕ)*δ:=
      add_le_add ((abs_add_le _ _).trans (add_le_add hLocal hr)) hl
    _=_:=by ring

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
variable (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)

/-- True crossing edge comparison with its OWN original physical
rooted predictor linear value: retain all pair and sampled read
arguments, same actual tree roots and centered derivative. -/
theorem actualOldCrossingEdgeRootedAxialBound432(e:Link N.val)
    (hRootL:D.rootL=root e.1)(hRootR:D.rootR=root (advance e.1 e.2))
    (hLocal:|B e|≤δ)
    (hLread:∀f∈actualRouteReads (root e.1) (route e.1),|B f|≤δ)
    (hRread:∀f∈actualRouteReads (root (advance e.1 e.2)) (route (advance e.1 e.2)),|B f|≤δ)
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
      (φ(advance e.1 e.2)-φ(root (advance e.1 e.2)))-(φ e.1-φ(root e.1)):=by
    rw [hsub]
    simp only [Pi.sub_apply,gradient]
    ring
  rw [he]
  calc
    _≤|B e-actualFirstRecordRootedBondLinear432 D B+
      (φ(advance e.1 e.2)-φ(root (advance e.1 e.2)))|+|φ e.1-φ(root e.1)|:=abs_sub _ _
    _≤(|B e-actualFirstRecordRootedBondLinear432 D B|+
      |φ(advance e.1 e.2)-φ(root (advance e.1 e.2))|)+|φ e.1-φ(root e.1)|:=
      add_le_add_right (abs_add_le _ _) _
    _≤((δ+(4*(actualFirstRecordPairMax432 D:ℝ)+L)*δ)+(4*(L-1):ℕ)*δ)+(4*(L-1):ℕ)*δ:=
      add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add hLocal hQ)) hr) hl
    _=_:=by ring

end
end Step17Source.Occupied.Marked
