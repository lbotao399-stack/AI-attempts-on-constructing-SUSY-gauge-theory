import ActualOldNativeAllChannelCanonicalSelectedRows432
/-! Literal original ell outside support lemma only, from the exact original
PhysicalRowOutside source. Other physical DF/DQ lemmas remain in
canonical native read-support file and are not coimported twice. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
local instance b1EllOutsideReboundN : NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeAffineEllOutside432(F:FlatSymbol HistTwo HistTwo)(U:Config N.val)
    (cut:ℕ)(f g:RegisteredFace N.val)(a b:Fin 3)
    (hg:g∉actualOldNativeAffineReachedFineFaces432 cut f):
    actualCanonicalGaugeCoefficient F U cut f.1 g.1 f.2 g.2 a b=0:=by
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro z _
  dsimp only
  have hn:¬((canonicalRoute (boundedLiftVector cut z)).length≤cut ∧
      endSigned f.1 (canonicalRoute (boundedLiftVector cut z))=g.1):=by
    intro h
    apply hg
    simp only [actualOldNativeAffineReachedFineFaces432,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Or.inr ⟨z,h⟩
  simp [hn]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineEllOutside432
