import RatioGas.Complete

/-! Glue the actual minimizing covers along intersections. A nonempty family at one prescribed site needs no added root ball. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
  (S : Finset (Site m)) (z : Site m) (r : ℕ) {v : Finset I}

omit [NeZero m] in
theorem lose (h : attached A S v) {i : I} (g : z ∈ A i) :
    attached A (S ∪ A i) (v.erase i) := by
  refine erase A S z ?_ g
  intro P start
  exact h P fun j hj k => start j hj fun e => k (Disjoint.mono_right (Finset.subset_insert z S) e)

theorem cover (h : attached A S v) :
    coverNumber r (S ∪ v.biUnion A) ≤ coverNumber r S + ∑ i ∈ v, coverNumber r (A i) := by
  induction v using Finset.strongInductionOn generalizing S with
  | _ v prev =>
    rcases v.eq_empty_or_nonempty with rfl|n
    · simp
    obtain ⟨i,hi,hg⟩ := initial A S h n
    obtain ⟨x,hx,hz⟩ := Finset.not_disjoint_iff.mp hg
    have b := prev _ (Finset.erase_ssubset hi) _ (lose A S x h hx)
    have e : S ∪ A i ∪ (v.erase i).biUnion A = S ∪ v.biUnion A := by
      rw [Finset.union_assoc,← Finset.biUnion_insert,Finset.insert_erase hi]
    rw [e] at b
    refine b.trans ((Nat.add_le_add_right (cover_union r hz hx) _).trans_eq ?_)
    rw [Nat.add_assoc,Finset.add_sum_erase v (fun j => coverNumber r (A j)) hi]

theorem root_cover (n : v.Nonempty) (h : attached A {z} v) :
    coverNumber r (v.biUnion A) ≤ ∑ i ∈ v, coverNumber r (A i) := by
  obtain ⟨i,hi,hg⟩ := initial A {z} h n
  have hz : z ∈ A i := by simpa using hg
  have g := erase A ∅ z h hz
  rw [Finset.empty_union] at g
  have e := cover A _ r g
  rwa [← Finset.biUnion_insert,Finset.insert_erase hi,
    Finset.add_sum_erase v (fun j => coverNumber r (A j)) hi] at e

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.lose
#print axioms XuGap.RatioGas.cover
#print axioms XuGap.RatioGas.root_cover
