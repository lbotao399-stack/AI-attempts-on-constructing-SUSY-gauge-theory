import OrderedIndex.Correction

/-! The centering terms belong to the same exceptional integral as the whole product. -/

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

theorem step (H : Insertion r.geometry.n) (ha : A ∈ Good r.geometry.n)
    (l : List (Insertion r.geometry.n)) :
    H * after r (A :: l) =
      (2 * bad r A) • (H * after r l) +
      H * rotated (center r A) * after r l := by
  rw [after_cons, center_change r ha, add_mul, mul_add, smul_mul_assoc, one_mul,
    mul_smul_comm, ← mul_assoc, add_comm]

theorem telescope (h : Regular r l) (a : A ∈ Good r.geometry.n) :
    average r (A * after r l) - average r (A * rotated (product r l)) =
      2 * bad r (correction r A l) := by
  induction l generalizing A with
  | nil =>
    have e : rotated (1 : Insertion r.geometry.n) = 1 := by
      funext U
      exact map_one (twist r.geometry.n Complex.I)
    have z : bad r 0 = 0 := by
      have t := bad_smul r 0 (good_one r)
      rwa [zero_smul, zero_mul] at t
    change average r (A * 1) - average r (A * rotated 1) = _
    rw [correction, z, e, sub_self, mul_zero]
  | cons X l ih =>
    obtain ⟨x,g⟩ := h.split
    have b := good_mul a (good_rotated (good_center r x))
    have d := good_mul a (good_after r g)
    have e := ih g b
    rw [step r A x, product_cons, rotated_mul, ← mul_assoc A (rotated _),
        average_add r ((Compact.Good _).smul_mem _ d) (good_mul b (good_after r g)),
        average_smul, correction, bad_add r ((Compact.Good _).smul_mem _ x)
          (good_correction r g b), bad_smul r _ x, add_sub_assoc, e]
    ring

/-- The actual product with a linear combination of the original single fields subtracted. -/
def response (l : List (Insertion r.geometry.n)) : Insertion r.geometry.n :=
  product r l - correction r 1 l

theorem good_response (h : Regular r l) : response r l ∈ Good r.geometry.n :=
  Submodule.sub_mem _ (good_product r h) (good_correction r h (good_one r))

theorem exact_difference (h : Regular r l) :
    average r (product r l) - average r (after r l) = 2 * bad r (response r l) := by
  have e := telescope r h (good_one r)
  rw [one_mul, one_mul] at e
  rw [response, bad_sub r (good_product r h) (good_correction r h (good_one r)),
    mul_sub, twice_bad r (good_product r h), ← e]
  ring

end OrderedIndex

#print axioms OrderedIndex.step
#print axioms OrderedIndex.telescope
#print axioms OrderedIndex.good_response
#print axioms OrderedIndex.exact_difference
