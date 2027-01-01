import OrderedIndex.Ceiling
import OrderedIndex.Cost

/-! Count the available slots with the sum of the individual label bounds. Scalar coefficients of the linear correction cost no extra slots. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
namespace OrderedIndex

variable (r : ActualU1FiniteRegulator)
    {ι : Type} {d : ι → ℕ} {F : ι → Insertion r.geometry.n}
    {w : List ι} (U : r.gaugeConfig)

theorem center_cost {A : Insertion r.geometry.n} {a : ℕ} (ha : A U ∈ room r.geometry.n a) :
    center r A U ∈ room r.geometry.n a := by
  rw [center, Pi.sub_apply, Pi.smul_apply, Pi.one_apply]
  exact Submodule.sub_mem _ ha (Submodule.smul_mem _ _ (room_one _))

theorem product_cost (h : ∀ j ∈ w, F j U ∈ room r.geometry.n (d j)) :
    product r (w.map F) U ∈ room r.geometry.n (w.map d).sum := by
  induction w with
  | nil => exact room_one _
  | cons j w ih =>
    simp only [List.map_cons, product_cons, Pi.mul_apply, List.sum_cons]
    exact room_mul (center_cost r U (h j List.mem_cons_self)) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem correction_cost (H : Insertion r.geometry.n) (h : ∀ j ∈ w, F j U ∈ room r.geometry.n (d j)) :
    correction r H (w.map F) U ∈ room r.geometry.n (w.map d).sum := by
  induction w generalizing H with
  | nil => exact Submodule.zero_mem _
  | cons j w ih =>
    simp only [List.map_cons, correction, Pi.add_apply, Pi.smul_apply, List.sum_cons]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (raise (Nat.le_add_right _ _) (h j List.mem_cons_self))
    · exact raise (Nat.le_add_left _ _) (ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht)))

theorem response_cost (h : ∀ j ∈ w, F j U ∈ room r.geometry.n (d j)) :
    response r (w.map F) U ∈ room r.geometry.n (w.map d).sum := by
  exact Submodule.sub_mem _ (product_cost r U h) (correction_cost r U _ h)

end OrderedIndex

#print axioms OrderedIndex.center_cost
#print axioms OrderedIndex.product_cost
#print axioms OrderedIndex.correction_cost
#print axioms OrderedIndex.response_cost
