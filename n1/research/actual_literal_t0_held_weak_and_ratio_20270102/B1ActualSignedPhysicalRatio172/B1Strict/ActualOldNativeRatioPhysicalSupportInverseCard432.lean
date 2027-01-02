import ActualOldNativeRatioPhysicalColumnBallCard432
/-! Exact inverse root count for supplied actual formula cover support:
if a true cover center lies within native parent radius D of its
original physical read vertex, all inverse hits lie in true parent
column ball. Per-vertex coarse-block cover count remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualCenteredCellLabelCount851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1InvColN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1InvColM:NeZero M.val:=⟨M.ne_zero⟩
variable {X:Type}[DecidableEq X]
theorem actualOldNativeRatioPhysicalSupportInverseCard432(hL:0<L)(hNM:N.val=L*M.val)
    (P:(Link N.val×Fin 3)→Finset X)(center:X→NativeSite M.val)(D:ℕ)
    (hP:∀p x,x∈P p→nativeSupDist (center x) (actualOldNativePhysicalColumnAnchor432 N M L p)≤D)(x:X):
    ((Finset.univ:Finset (Link N.val×Fin 3)).filter (fun p=>x∈P p)).card≤(2*D+1)^4*(12*L^4):=by
  have hsub:((Finset.univ:Finset (Link N.val×Fin 3)).filter (fun p=>x∈P p))⊆
      (Finset.univ.filter (fun p=>nativeSupDist (center x) (actualOldNativePhysicalColumnAnchor432 N M L p)≤D)):=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP p x (Finset.mem_filter.mp hp).2⟩
  exact (Finset.card_le_card hsub).trans (actualOldNativeRatioPhysicalColumnBallCard432 N M L hL hNM (center x) D)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPhysicalSupportInverseCard432
