import Layers
import Mathlib.Data.Finset.Sort

noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-! Extend the increasing enumeration after the last actual layer. -/

def enumerate (t : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < t.card then t.orderEmbOfFin rfl ⟨i, h⟩ else t.sup id + i + 1

theorem enumerate_mem (t : Finset ℕ) {i : ℕ} (hi : i < t.card) :
    enumerate t i ∈ t := by
  rw [enumerate, dif_pos hi]
  exact t.orderEmbOfFin_mem rfl _

theorem enumerate_strict (t : Finset ℕ) : StrictMono (enumerate t) := by
  intro i j hij
  by_cases hj : j < t.card
  · have hi := hij.trans hj
    rw [enumerate, enumerate, dif_pos hi, dif_pos hj]
    exact (t.orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin t.card) < ⟨j, hj⟩ from hij)
  by_cases hi : i < t.card
  · have h : enumerate t i ≤ t.sup id := Finset.le_sup (f := id) (enumerate_mem t hi)
    conv_rhs => rw [enumerate, dif_neg hj]
    omega
  rw [enumerate, enumerate, dif_neg hi, dif_neg hj]
  omega

theorem cut_count {α : Type*} (W : ℕ → Finset α) (L : ℕ)
    (s : Finset α) (t : Finset ℕ)
    (alphabet : ∀ i, W i ⊆ s) (survive : ∀ i ∈ t, exposed W L i) :
    t.card < (2*L+1)^s.card := by
  refine lt_of_not_ge ?_
  intro h
  apply layer_bound W L s.card s (enumerate t) (enumerate_strict t) le_rfl
  · exact fun i _ _ ↦ alphabet i
  · intro i hi
    exact survive _ (enumerate_mem t (hi.trans_le h))

#print axioms Overlap.Rays.enumerate
#print axioms Overlap.Rays.enumerate_mem
#print axioms Overlap.Rays.enumerate_strict
#print axioms Overlap.Rays.cut_count

end Overlap.Rays
