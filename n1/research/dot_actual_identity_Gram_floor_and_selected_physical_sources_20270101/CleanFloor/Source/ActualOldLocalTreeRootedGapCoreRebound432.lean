import ActualOldLocalPatchAxialResidualRebound432
import ActualOldNativeCenteredForestCoreRebound432
import ActualFirstRootedBondLinearBoundRebound432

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

variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldPhysicalForestMask432 (L:ℕ)(hL:0<L)(hn:n=L*m)
 (tag:Site m→FrameOrder)(e:Link n):Bool:=by
 classical exact decide (∃x:Site n,e∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hn x)
  (actualOldNativeTreeRoute432 L tag x))
theorem actualOldPhysicalForestMask_mem432 (L:ℕ)(hL:0<L)(hn:n=L*m)
 (tag:Site m→FrameOrder)(e:Link n): actualOldPhysicalForestMask432 L hL hn tag e=true ↔
 ∃x:Site n,e∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hn x) (actualOldNativeTreeRoute432 L tag x):=by
 classical
 simp [actualOldPhysicalForestMask432]

section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
variable (A:Cochain N.val)(φ:Site N.val→ℝ)(δ:ℝ)(hδ:0≤δ)
variable (hTree:∀e,actualOldPhysicalForestMask432 L hL hNM tag e=true→A e=0)
local notation "B" => A-gradient φ
include hδ hTree

theorem actualOldTreeAxialEndpointBound432(x:Site N.val)
    (hread:∀e∈actualRouteReads ((actualOldNativeCenteredRoot432 L hL hNM x)) ((actualOldNativeTreeRoute432 L tag x)),|B e|≤δ):
    |φ x-φ ((actualOldNativeCenteredRoot432 L hL hNM x))|≤(4*(L-1):ℕ)*δ:=by
  have hAread:∀e∈actualRouteReads ((actualOldNativeCenteredRoot432 L hL hNM x)) ((actualOldNativeTreeRoute432 L tag x)),|A e|≤0:=by
    intro e he
    have hm:actualOldPhysicalForestMask432 L hL hNM tag e=true:=(actualOldPhysicalForestMask_mem432 L hL hNM tag e).2 ⟨x,he⟩
    simp [hTree e hm]
  have hAsum:=actualSumSigned_readBound432 A ((actualOldNativeCenteredRoot432 L hL hNM x)) ((actualOldNativeTreeRoute432 L tag x)) 0 (by norm_num) hAread
  have hzero:sumSigned A ((actualOldNativeCenteredRoot432 L hL hNM x)) ((actualOldNativeTreeRoute432 L tag x))=0:=by simpa using hAsum
  have hb:=actualSumSigned_readBound432 B ((actualOldNativeCenteredRoot432 L hL hNM x)) ((actualOldNativeTreeRoute432 L tag x)) δ hδ hread
  rw [actualSumSigned_sub432,signed_gradient,hzero,actualOldNativeTreeRouteEnd432 L hL hNM tag x,
    zero_sub,abs_neg] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast actualOldNativeTreeRouteLen432 L hL tag x) hδ)

theorem actualOldInternalEdgeAxialBound432(e:Link N.val)
    (hParent:physicalParent (m:=M.val) L e.1=physicalParent L (advance e.1 e.2))
    (hLocal:|B e|≤δ)
    (hLread:∀f∈actualRouteReads ((actualOldNativeCenteredRoot432 L hL hNM e.1)) ((actualOldNativeTreeRoute432 L tag e.1)),|B f|≤δ)
    (hRread:∀f∈actualRouteReads ((actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))) ((actualOldNativeTreeRoute432 L tag (advance e.1 e.2))),|B f|≤δ):
    |A e|≤(1+2*(4*(L-1):ℕ))*δ:=by
  have hl:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree e.1 hLread
  have hr:=actualOldTreeAxialEndpointBound432 L hL hNM tag A φ δ hδ hTree
      (advance e.1 e.2) hRread
  have hroot:(actualOldNativeCenteredRoot432 L hL hNM e.1)=(actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2)):=by
    unfold actualOldNativeCenteredRoot432
    rw [hParent]
  have he:A e=B e+(φ (advance e.1 e.2)-φ ((actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))))-
      (φ e.1-φ ((actualOldNativeCenteredRoot432 L hL hNM e.1))):=by
    rw [←hroot]
    simp only [Pi.sub_apply,gradient]
    ring
  rw [he]
  calc
    _≤|B e+(φ (advance e.1 e.2)-φ ((actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))))|+
      |φ e.1-φ ((actualOldNativeCenteredRoot432 L hL hNM e.1))|:=abs_sub _ _
    _≤(δ+(4*(L-1):ℕ)*δ)+(4*(L-1):ℕ)*δ:=
      add_le_add ((abs_add_le _ _).trans (add_le_add hLocal hr)) hl
    _=_:=by ring
end
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldTreeAxialEndpointBound432
#print axioms Step17Source.Occupied.Marked.actualOldInternalEdgeAxialBound432
