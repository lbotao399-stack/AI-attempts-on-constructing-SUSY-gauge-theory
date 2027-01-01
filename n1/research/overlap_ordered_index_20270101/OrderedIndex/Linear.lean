import OrderedIndex.Exceptional

/-! Linearity on the actual integrable domain. The index cut carries no new normalization. -/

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

theorem rotated_add (A B : Insertion r.geometry.n) :
    rotated (A + B) = rotated A + rotated B := by
  funext U
  exact map_add (twist _ _) _ _

theorem rotated_mul (A B : Insertion r.geometry.n) :
    rotated (A * B) = rotated A * rotated B := by
  funext U
  exact map_mul (twist _ _) _ _

theorem rotated_smul (c : ℂ) (A : Insertion r.geometry.n) :
    rotated (c • A) = c • rotated A := by
  funext U
  exact map_smul (twist r.geometry.n Complex.I) c (A U)

theorem bad_add (ha : A ∈ Good r.geometry.n) (hb : B ∈ Good r.geometry.n) :
    bad r (A + B) = bad r A + bad r B := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [mul_add, twice_bad r ((Compact.Good _).add_mem ha hb), twice_bad r ha,
    twice_bad r hb, rotated_add, average_add r ha hb,
    average_add r (good_rotated ha) (good_rotated hb)]
  ring

theorem bad_smul (c : ℂ) (ha : A ∈ Good r.geometry.n) :
    bad r (c • A) = c * bad r A := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [twice_bad r ((Compact.Good _).smul_mem c ha), rotated_smul, average_smul, average_smul,
    mul_left_comm (2:ℂ) c, twice_bad r ha, mul_sub]

theorem bad_sub (ha : A ∈ Good r.geometry.n) (hb : B ∈ Good r.geometry.n) :
    bad r (A - B) = bad r A - bad r B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B,
    bad_add r ha ((Compact.Good _).smul_mem _ hb), bad_smul r _ hb, neg_one_mul, sub_eq_add_neg]

end OrderedIndex

#print axioms OrderedIndex.rotated_add
#print axioms OrderedIndex.rotated_mul
#print axioms OrderedIndex.rotated_smul
#print axioms OrderedIndex.bad_add
#print axioms OrderedIndex.bad_smul
#print axioms OrderedIndex.bad_sub
