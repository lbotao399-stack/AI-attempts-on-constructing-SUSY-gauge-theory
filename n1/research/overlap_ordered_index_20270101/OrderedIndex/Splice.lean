import OrderedIndex.Array

/-! An ordered comparison with one marked error per summand, even for noncommuting insertions. The center of the error is taken before multiplication. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
namespace OrderedIndex

variable (r : ActualU1FiniteRegulator)
    {ι : Type} {F G : ι → Insertion r.geometry.n} {w : List ι}

theorem center_sub {A B : Insertion r.geometry.n}
    (a : A ∈ Good r.geometry.n) (b : B ∈ Good r.geometry.n) :
    center r (A - B) = center r A - center r B := by
  rw [center, center, center, average_sub r a b, sub_smul]
  abel

/-- A prefix of G, the single centered difference, and the remaining suffix of F. -/
def splice (F G : ι → Insertion r.geometry.n) : List ι → Insertion r.geometry.n
  | [] => 0
  | p :: t => center r (F p - G p) * product r (t.map F) +
      center r (G p) * splice F G t

theorem splice_eq (a : ∀ p ∈ w, F p ∈ Good r.geometry.n)
    (b : ∀ p ∈ w, G p ∈ Good r.geometry.n) :
    splice r F G w = product r (w.map F) - product r (w.map G) := by
  induction w with
  | nil => simp [splice]
  | cons p w ih =>
    rw [List.forall_mem_cons] at a b
    rw [splice, center_sub r a.1 b.1, ih a.2 b.2, List.map_cons, List.map_cons,
        product_cons, product_cons, sub_mul, mul_sub]
    abel

theorem splice_good (a : Regular r (w.map F)) (b : Regular r (w.map G)) :
    splice r F G w ∈ Good r.geometry.n := by
  rw [splice_eq r (fun p h => a (F p) (List.mem_map_of_mem h))
    (fun p h => b (G p) (List.mem_map_of_mem h))]
  exact Submodule.sub_mem _ (good_product r a) (good_product r b)

theorem splice_average (a : Regular r (w.map F)) (b : Regular r (w.map G)) :
    average r (splice r F G w) =
      average r (product r (w.map F)) - average r (product r (w.map G)) := by
  rw [splice_eq r (fun p h => a (F p) (List.mem_map_of_mem h))
    (fun p h => b (G p) (List.mem_map_of_mem h))]
  exact average_sub r (good_product r a) (good_product r b)

end OrderedIndex

#print axioms OrderedIndex.center_sub
#print axioms OrderedIndex.splice_eq
#print axioms OrderedIndex.splice_good
#print axioms OrderedIndex.splice_average
