import ActualOldNativeRawSharedInternalEdgeEquiv432
import ActualOldNativeCoarseBoundarySet432

/-! One actual larger lifted rectangle for all four original
selected predictor endpoint patches around an actual coarse
positive face. Side p+2L, centered at its true coarse root.
Every smaller patch embeds by literal positive coordinate
translate, no shortest-path replacement. Source-only. -/
noncomputable section
set_option maxHeartbeats 800000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val
local notation "P" => ActualStationaryRectPoint432

/-- Exact cyclic corner's relative coarse displacement. -/
def actualOldCoarseBoxCornerBits432(f:C)(k:Fin 4)(j:Fin 4):Bool:=
  decide (((k=1∨k=2)∧j=orderedFaceAxis f.2 0)∨
    ((k=2∨k=3)∧j=orderedFaceAxis f.2 1))

def actualOldCoarseBoxPatchEmbed432(p L:ℕ)(bits:Fin 4→Bool)(x:P p):P (p+2*L):=
  fun j=>⟨(x j).val+L+(if bits j then L else 0),by
    have h:=(x j).isLt
    split <;> omega⟩

theorem actualOldCoarseBoxPatchEmbedInjective432(p L:ℕ)(bits:Fin 4→Bool):
    Function.Injective (actualOldCoarseBoxPatchEmbed432 p L bits):=by
  intro x y h
  funext j
  apply Fin.ext
  have hh:=congrArg Fin.val (congrFun h j)
  change (x j).val+L+(if bits j then L else 0)=(y j).val+L+(if bits j then L else 0) at hh
  omega

theorem actualOldCoarseBoxPatchOffset432(p L:ℕ)(hp:0<p)(bits:Fin 4→Bool)(x:P p)(j:Fin 4):
    actualOldFramePatchOffset432 (p+2*L) (actualOldCoarseBoxPatchEmbed432 p L bits x) j=
      actualOldFramePatchOffset432 p x j+(if bits j then (L:ℤ) else 0):=by
  unfold actualOldFramePatchOffset432 actualOldCoarseBoxPatchEmbed432
  have hh:(p+2*L-1)/2=(p-1)/2+L:=by omega
  rw [hh]
  by_cases h:bits j <;> simp [h] <;> push_cast <;> ring

theorem actualOldFineCenterAdvanceCoord432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (y:Site M.val)(i j:Fin 4):
    actualOldNativeCoord432 (fineCenter L hL hNM (advance y i)) j=
      actualOldNativeCoord432 (fineCenter L hL hNM y) j+
        if i=j then (L:ZMod N.val) else 0:=by
  have h:=fineCenterStraightEnd L hL hNM y i
  change endSigned (fineCenter L hL hNM y) (List.replicate L (.inl i))=
    fineCenter L hL hNM (advance y i) at h
  rw [←h,actualOldNativeCoordEndSigned432]
  by_cases h:i=j <;> simp [signedNet,stepCount_replicate,h]

theorem actualOldCoarseBoxCornerCoord432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (f:C)(k j:Fin 4):
    actualOldNativeCoord432 (fineCenter L hL hNM (actualOldNativeCoarseBoundaryVertex432 f k)) j=
      actualOldNativeCoord432 (fineCenter L hL hNM f.1) j+
      if actualOldCoarseBoxCornerBits432 f k j then (L:ZMod N.val) else 0:=by
  have hij:orderedFaceAxis f.2 0≠orderedFaceAxis f.2 1:=
    ne_of_lt (actualOldNativePositiveFaceAxes432 f.2)
  fin_cases k <;>
    simp [actualOldNativeCoarseBoundaryVertex432,actualOldCoarseBoxCornerBits432,actualOldFineCenterAdvanceCoord432]
  all_goals by_cases h:j=orderedFaceAxis f.2 0 <;>
    by_cases h':j=orderedFaceAxis f.2 1 <;> simp_all [eq_comm,add_assoc]

theorem actualOldCoarseBoxPatchSite432
    (p L:ℕ)(hp:0<p)(hL:0<L)(hNM:N.val=L*M.val)(f:C)(k:Fin 4)(x:P p):
    actualOldFramePatchSite432 (fineCenter L hL hNM f.1) (p+2*L)
      (actualOldCoarseBoxPatchEmbed432 p L (actualOldCoarseBoxCornerBits432 f k) x)=
    actualOldFramePatchSite432 (fineCenter L hL hNM (actualOldNativeCoarseBoundaryVertex432 f k)) p x:=by
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j
  rw [actualOldNativeRectSiteCoord432,actualOldNativeRectSiteCoord432,actualOldCoarseBoxCornerCoord432]
  change _+((actualOldFramePatchOffset432 (p+2*L)
    (actualOldCoarseBoxPatchEmbed432 p L (actualOldCoarseBoxCornerBits432 f k) x) j:ℤ):ZMod N.val)=
    _+((actualOldFramePatchOffset432 p x j:ℤ):ZMod N.val)
  rw [actualOldCoarseBoxPatchOffset432 p L hp]
  by_cases h:actualOldCoarseBoxCornerBits432 f k j <;> simp [h] <;> push_cast <;> ring

/-- Each internal small-patch edge corresponds to a genuinely
internal edge of the one common larger rectangle. -/
theorem actualOldCoarseBoxPatchInternal432(p L:ℕ)(bits:Fin 4→Bool)(x:P p)(i:Fin 4)
    (hx:actualOldRectInternalEdge432 p x i):
    actualOldRectInternalEdge432 (p+2*L) (actualOldCoarseBoxPatchEmbed432 p L bits x) i:=by
  unfold actualOldRectInternalEdge432 at *
  change (x i).val+L+(if bits i then L else 0)+1<p+2*L
  split <;> omega

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldCoarseBoxPatchSite432
#print axioms Step17Source.Occupied.Marked.actualOldCoarseBoxPatchInternal432
