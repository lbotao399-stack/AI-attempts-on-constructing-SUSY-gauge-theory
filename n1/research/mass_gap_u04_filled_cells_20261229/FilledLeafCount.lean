import XuGap.CellsLeafInput
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact source count of a filled word

The grid uses signed indices. The hypothesis is multiset equality,
so no ordering of the fermionic factors is changed to do this count.
-/

noncomputable section
open LatticeGap GoT LatticeDag.BoundsSplit
namespace XuGap.Filled

theorem grid_card (H : ℕ) : (grid H).card = (2*H)^4 := by
  simp [grid,box,Fintype.card_piFinset,Int.card_Ico]
  omega

theorem filled_count {𝓥 : Finset Label} {k r H : ℕ} {ε ℓ δ : ℝ} {w : Word}
    (hw : Filled 𝓥 k r ε ℓ δ (grid H) w) :
    w.length ≤ k * (2*H)^4 := by
  obtain ⟨c,hc,he⟩ := hw
  calc
    _ = Multiset.card (w : Multiset Mark) := rfl
    _ = ∑ n ∈ grid H, (c n).length := by
      rw [he,Multiset.card_sum]
      rfl
    _ ≤ ∑ _ ∈ grid H, k := Finset.sum_le_sum fun n hn => (hc n hn).len
    _ = _ := by rw [Finset.sum_const,grid_card,smul_eq_mul,mul_comm]

#print axioms XuGap.Filled.grid_card
#print axioms XuGap.Filled.filled_count

end XuGap.Filled
