import XuGap.GaugePairWord

/-!
# Local gauge invariance of the paired source
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {L P : Type*} [Fintype L] [DecidableEq L]
  [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
theorem colour_source_gauge (x : L → BoxSite n) (g : BoxSite n → GaugeSU)
    (d : (Paired L ⊕ Paired P) ≃ FullSlot n) (A : CBlock (FullSlot n)) :
    (∑ c : L → Fin 3, sourceTop d A (pairedRows x c * fullGauge g)) =
      ∑ c : L → Fin 3, sourceTop d A (pairedRows x c) := by
  unfold sourceTop berezinTop
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun (c : L → Fin 3) σ =>
      permutationWeight σ * sourceWord d A (pairedRows x c) σ)]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [sourceWord, ← Finset.sum_mul, colour_word_gauge]

theorem colour_insertion_gauge (x : L → BoxSite n) (g : BoxSite n → GaugeSU)
    (e : (L ⊕ P) ≃ MajoranaPairs n) (A : CBlock (FullSlot n)) :
    (∑ c : L → Fin 3, orderedInsertion e ((fullGauge g)ᵀ * A * fullGauge g) (pairedRows x c)) =
      ∑ c : L → Fin 3, orderedInsertion e A (pairedRows x c) := by
  let W := fullGauge g
  let B := Wᵀ * A * W
  have h := colour_source_gauge x g ((groupedSlots e).trans (physicalOrder n)) B
  simp only [← orderedInsertion_slots] at h
  rw [← h]
  simp only [B, W, orderedInsertion_congruence, fullGauge_det, mul_one]

end XuGap

#print axioms XuGap.colour_source_gauge
#print axioms XuGap.colour_insertion_gauge
