import XuGap.TensorSlots

/-!
# Extend tensor transformation identities from pairs of coordinate slots
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}

variable (A : Module.End ℂ V) (a : Module.End ℂ (SlotSpace m))
    (O Q : SlotPairing m V)

theorem slotPairs_transform
    (h : ∀ i j, A (O (slotUnit i) (slotUnit j)) = Q (a (slotUnit i)) (a (slotUnit j)))
    (x y : SlotSpace m) : A (O x y) = Q (a x) (a y) := by
  rw [slotPairs_self O,slotPairs_map,slotPairs_read Q a a]
  simp_rw [h]

theorem slotPairs_derive
    (h : ∀ i j, A (O (slotUnit i) (slotUnit j)) =
      O (a (slotUnit i)) (slotUnit j) + O (slotUnit i) (a (slotUnit j)))
    (x y : SlotSpace m) : A (O x y) = O (a x) y + O x (a y) := by
  rw [slotPairs_self O,slotPairs_map]
  simp_rw [h]
  rw [slotPairs_add]
  exact congrArg₂ (· + ·) (slotPairs_read O a 1 x y).symm (slotPairs_read O 1 a x y).symm

#print axioms XuGap.slotPairs_transform
#print axioms XuGap.slotPairs_derive

end XuGap
