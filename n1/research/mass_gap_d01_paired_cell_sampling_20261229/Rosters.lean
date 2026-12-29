import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000

/-!
Selecting powers on the two copies of a positive polynomial.
The degree-two label has only one splitting. The second sum
may be taken independently because each full assignment can
be read from the two sublists.
-/

variable {ι A B X : Type*}

def splitOK (multiplicity : ι → ℕ) (left right : ι → Bool) : Prop :=
  ∀ i, (left i).toNat + (right i).toNat = multiplicity i

theorem both_for_double {m : ι → ℕ} {l r : ι → Bool} (h : splitOK m l r)
    {i : ι} (double : m i = 2) : l i = true ∧ r i = true := by
  have q := (h i).trans double
  cases hl : l i <;> cases hr : r i <;> simp_all

theorem either_for_single {m : ι → ℕ} {l r : ι → Bool} (h : splitOK m l r)
    {i : ι} (single : m i = 1) : r i = !(l i) := by
  have q := (h i).trans single
  cases hl : l i <;> cases hr : r i <;> simp_all

theorem occupancy_sum (s : Finset ι) {m : ι → ℕ} {l r : ι → Bool}
    (h : splitOK m l r) :
    (∑ i ∈ s, (l i).toNat) + (∑ i ∈ s, (r i).toNat) = ∑ i ∈ s, m i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ h i

theorem pair_injection {left : X → A} {right : X → B}
    (recover : A → B → X) (h : ∀ x, recover (left x) (right x) = x) :
    Function.Injective (fun x ↦ (left x, right x)) := by
  intro x y e
  have q := congrArg (fun a : A × B ↦ recover a.1 a.2) e
  exact (h x).symm.trans (q.trans (h y))

theorem independent_sums (s : Finset X) (a : Finset A) (b : Finset B)
    (left : X → A) (right : X → B) (u : A → ℝ) (v : B → ℝ)
    (hu : ∀ i ∈ a, 0 ≤ u i) (hv : ∀ j ∈ b, 0 ≤ v j)
    (hl : ∀ x ∈ s, left x ∈ a) (hr : ∀ x ∈ s, right x ∈ b)
    (inj : Set.InjOn (fun x ↦ (left x, right x)) ↑s) :
    ∑ x ∈ s, u (left x) * v (right x) ≤ (∑ i ∈ a, u i) * ∑ j ∈ b, v j := by
  classical
  let f := fun x ↦ (left x, right x)
  let g := fun z : A × B ↦ u z.1 * v z.2
  calc
    _ = ∑ z ∈ s.image f, g z := (Finset.sum_image inj).symm
    _ ≤ ∑ z ∈ a ×ˢ b, g z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_product.mpr ⟨hl x hx, hr x hx⟩
      · intro z hz _
        obtain ⟨i, j⟩ := Finset.mem_product.mp hz
        exact mul_nonneg (hu _ i) (hv _ j)
    _ = _ := by
      simp only [Finset.sum_product, g, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

theorem power_count (ρ : ℝ) (d l r : ℕ) :
    ρ ^ (2 * (d + l)) * ρ ^ (2 * (d + r)) = ρ ^ (2 * (2 * d + l + r)) := by
  rw [← pow_add]
  congr 1
  omega

#print axioms Overlap.CellPairs.splitOK
#print axioms Overlap.CellPairs.both_for_double
#print axioms Overlap.CellPairs.either_for_single
#print axioms Overlap.CellPairs.occupancy_sum
#print axioms Overlap.CellPairs.pair_injection
#print axioms Overlap.CellPairs.independent_sums
#print axioms Overlap.CellPairs.power_count

end Overlap.CellPairs
