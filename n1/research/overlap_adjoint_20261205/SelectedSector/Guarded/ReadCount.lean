import Guarded.GuardCost

/-! Bound the set of possible new physical events by the actual union cover. The injection retains the within-cell coordinate and physical edge direction. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open ConnectedGas OccupiedCover ActualNativeFaceSelectorBall851
variable {J I D : Type} [Fintype D] [DecidableEq J]
    {m n : ℕ} [NeZero m] (b : ℕ) (A : I → Finset (Site m)) (u : Fin n → I)
    (g : I → Record (Site m) J) (loc : J ↪ Site m × D)
    (keep : ∀ i, (g i).query ⊆ A i) (includes : ∀ i j, j ∈ (g i).guards → (loc j).1 ∈ (g i).query)
    (old : Finset J)

include keep includes in
omit [NeZero m] [Fintype D] in
theorem located (j : J) (h : j ∈ guards (g ∘ u)) : (loc j).1 ∈ carrier A u := by
  obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨i,hi,keep _ (includes _ _ (List.mem_toFinset.mp hj))⟩

include keep includes in
theorem count_reads :
    (guards (g ∘ u) \ old).card ≤
      coverNumber b (carrier A u) * (2*b+1)^4 * Fintype.card D := by
  let t := carrier A u ×ˢ (Finset.univ : Finset D)
  have sub : Set.MapsTo loc ↑(guards (g ∘ u) \ old) ↑t := by
    intro j hj
    exact Finset.mem_product.mpr ⟨located A u g loc keep includes j
      (Finset.mem_sdiff.mp hj).1,Finset.mem_univ _⟩
  refine (Finset.card_le_card_of_injOn _ sub loc.injective.injOn).trans ?_
  unfold t
  rw [Finset.card_product,Finset.card_univ]
  exact Nat.mul_le_mul_right _ (size_le b _)

variable {q : ℝ} (nn : 0 ≤ q)
    (delay : q*(2*(b:ℝ)+1)^4 * Fintype.card D ≤ 1)

include keep includes nn delay in
theorem one_unit :
    Real.exp (q * (guards (g ∘ u) \ old).card) ≤
      Real.exp (coverNumber b (carrier A u)) := by
  apply Real.exp_le_exp.mpr
  have e : ((guards (g ∘ u) \ old).card:ℝ) ≤
      coverNumber b (carrier A u) * (2*(b:ℝ)+1)^4 * Fintype.card D := by
    exact_mod_cast count_reads b A u g loc keep includes old
  refine (mul_le_mul_of_nonneg_left e nn).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_comm q _,mul_assoc,mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by simpa only [mul_assoc] using delay)

end
end XuGap.Guarded
#print axioms XuGap.Guarded.located
#print axioms XuGap.Guarded.count_reads
#print axioms XuGap.Guarded.one_unit
