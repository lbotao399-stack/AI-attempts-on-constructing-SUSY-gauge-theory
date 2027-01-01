import OrderedIndex.Linear

/-! Each field keeps its own ordered mean. Switching the order of rotation and centering costs one signed measurement. -/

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

def center (A : Insertion r.geometry.n) : Insertion r.geometry.n := A - average r A • 1

theorem good_one : (1 : Insertion r.geometry.n) ∈ Good r.geometry.n :=
  good_const _

theorem good_center (h : A ∈ Good r.geometry.n) : center r A ∈ Good r.geometry.n :=
  (Compact.Good _).sub_mem h ((Compact.Good _).smul_mem _ (good_one r))

theorem center_smul (c : ℂ) (A : Insertion r.geometry.n) :
    center r (c • A) = c • center r A := by
  rw [center, average_smul, center, smul_sub, smul_smul]

theorem center_change (h : A ∈ Good r.geometry.n) :
    center r (rotated A) = rotated (center r A) + (2 * bad r A) • 1 := by
  rw [twice_bad r h]
  have e : rotated (center r A) = rotated A - average r A • 1 := by
    funext U
    simp only [center, rotated, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
      map_sub, map_smul, map_one]
  rw [e, center, sub_smul]
  abel

def product (l : List (Insertion r.geometry.n)) : Insertion r.geometry.n :=
  (l.map (center r)).prod

def after (l : List (Insertion r.geometry.n)) : Insertion r.geometry.n :=
  product r (l.map rotated)

theorem product_cons (A : Insertion r.geometry.n) (l : List (Insertion r.geometry.n)) :
    product r (A :: l) = center r A * product r l := rfl

theorem after_cons (A : Insertion r.geometry.n) (l : List (Insertion r.geometry.n)) :
    after r (A :: l) = center r (rotated A) * after r l := rfl

end OrderedIndex

#print axioms OrderedIndex.good_one
#print axioms OrderedIndex.good_center
#print axioms OrderedIndex.center_smul
#print axioms OrderedIndex.center_change
#print axioms OrderedIndex.product_cons
#print axioms OrderedIndex.after_cons
