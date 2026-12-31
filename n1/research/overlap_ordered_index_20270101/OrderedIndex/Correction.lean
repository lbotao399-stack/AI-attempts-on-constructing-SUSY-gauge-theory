import OrderedIndex.Center

/-! Insert the scalar change at one position, with the original order on each side. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
open LatticeDag.Compact MeasureTheory
namespace OrderedIndex

variable (r : ActualU1FiniteRegulator) {A B : Insertion r.geometry.n}
  {l : List (Insertion r.geometry.n)}

def Regular (l : List (Insertion r.geometry.n)) : Prop :=
  ∀ A ∈ l, A ∈ Good r.geometry.n

theorem Regular.split (h : Regular r (A :: l)) : A ∈ Good r.geometry.n ∧ Regular r l := by
  rw [Regular, List.forall_mem_cons] at h
  exact h

theorem good_product (h : Regular r l) : product r l ∈ Good r.geometry.n := by
  induction l with
  | nil => exact good_one r
  | cons A l ih =>
    obtain ⟨a,b⟩ := h.split
    exact good_mul (good_center r a) (ih b)

theorem good_after (h : Regular r l) : after r l ∈ Good r.geometry.n := by
  apply good_product
  intro B hb
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hb
  exact good_rotated (h _ ha)

/-- The running prefix has already been centered and then rotated. The suffix
is rotated first. Each coefficient is measured in the unchanged vacuum. -/
def correction (H : Insertion r.geometry.n) : List (Insertion r.geometry.n) → Insertion r.geometry.n
  | [] => 0
  | A :: l =>
    average r (H * after r l) • A + correction (H * rotated (center r A)) l

theorem good_correction (h : Regular r l) (a : A ∈ Good r.geometry.n) :
    correction r A l ∈ Good r.geometry.n := by
  induction l generalizing A with
  | nil => rw [correction]; exact Submodule.zero_mem _
  | cons X l ih =>
    obtain ⟨x,g⟩ := h.split
    rw [correction]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ x)
      (ih g (good_mul a (good_rotated (good_center r x))))

end OrderedIndex

#print axioms OrderedIndex.Regular.split
#print axioms OrderedIndex.good_product
#print axioms OrderedIndex.good_after
#print axioms OrderedIndex.good_correction
