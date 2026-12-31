import OrderedIndex.Telescope

/-! A word of total phase minus one reads exactly its corrected exceptional integral. -/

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

/-- Physical order, with one charge per field. -/
theorem eigen_product {k : ℕ} (F : Fin k → Insertion r.geometry.n) (z : Fin k → ℂ)
    (he : ∀ j, rotated (F j) = z j • F j) :
    after r (List.ofFn F) = (∏ j, z j) • product r (List.ofFn F) := by
  induction k with
  | zero => simp [after, product]
  | succ k ih =>
    rw [List.ofFn_succ, after_cons, product_cons, Fin.prod_univ_succ, he, center_smul,
      ih (fun j => F j.succ) (fun j => z j.succ) (fun j => he j.succ),
      smul_mul_smul_comm]

theorem regular_list {k : ℕ} (F : Fin k → Insertion r.geometry.n)
    (hg : ∀ j, F j ∈ Good r.geometry.n) : Regular r (List.ofFn F) := by
  intro A hA
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
  exact hg j

theorem eigen_read {k : ℕ} (F : Fin k → Insertion r.geometry.n) (z : Fin k → ℂ)
    (hg : ∀ j, F j ∈ Good r.geometry.n) (he : ∀ j, rotated (F j) = z j • F j)
    (hz : (∏ j, z j) = -1) :
    average r (product r (List.ofFn F)) = bad r (response r (List.ofFn F)) := by
  have e := exact_difference r (regular_list r F hg)
  rw [eigen_product r F z he, hz, average_smul, neg_one_mul, sub_neg_eq_add, ← two_mul] at e
  exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) e

end OrderedIndex

#print axioms OrderedIndex.eigen_product
#print axioms OrderedIndex.regular_list
#print axioms OrderedIndex.eigen_read
