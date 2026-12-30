import OccupiedCover.Halo

/-! Adding each attached region once pays the sum of its cover numbers. Attachments can overlap or be empty repetitions of the same site. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

variable {s t : Finset (Site n)}

omit [NeZero n] in
theorem region_union (s t : Finset (Site n)) (b : ℕ) :
    region b (s ∪ t) = region b s ∪ region b t := by
  simp [region,Finset.union_biUnion]

theorem cover_union (b : ℕ) (hx : x ∈ s) (hy : x ∈ t) :
    coverNumber b (s ∪ t) ≤ coverNumber b s + coverNumber b t := by
  obtain ⟨A,ha,u,ea⟩ := realize b s
  obtain ⟨B,hb,v,eb⟩ := realize b t
  rw [← ea,← eb]
  refine le_trans (pay_cover (K := A ∪ B) ?_ ?_) (Finset.card_union_le _ _)
  · rw [region_union]
    exact ha.union hb (u hx) (v hy)
  · rw [region_union]
    exact Finset.union_subset_union u v

theorem add_roots {I : Type} (l : I → Finset (Site n)) (v : Finset I)
    (hit : ∀ i, ∃ x ∈ s, x ∈ l i) (b : ℕ) :
    coverNumber b (s ∪ v.biUnion l) ≤ coverNumber b s + ∑ i ∈ v, coverNumber b (l i) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih =>
    obtain ⟨x,hx,ex⟩ := hit i
    rw [Finset.biUnion_insert,Finset.union_comm (l i),← Finset.union_assoc,Finset.sum_insert hi]
    have u := cover_union b (Finset.mem_union_left (v.biUnion l) hx) ex
    omega

theorem many_hits {I : Type} (K : I → Finset (Site n)) (v : Finset I)
    (f : ∀ i, joins (region b (K i))) (e : ∀ i, ∃ x ∈ s, x ∈ region b (K i)) :
    coverNumber b (s ∪ v.biUnion (fun i => region b (K i))) ≤
      coverNumber b s + ∑ i ∈ v, (K i).card :=
  (add_roots _ v e b).trans (Nat.add_le_add_left
    (Finset.sum_le_sum (fun i _ => pay_cover (f i) (Finset.Subset.refl _))) _)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.region_union
#print axioms XuGap.OccupiedCover.cover_union
#print axioms XuGap.OccupiedCover.add_roots
#print axioms XuGap.OccupiedCover.many_hits
