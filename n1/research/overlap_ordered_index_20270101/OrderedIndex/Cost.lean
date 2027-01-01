import OrderedIndex.Room

/-! From the dimension of one renormalized label to the number of available slots, for all terms in the profile. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
open LatticeDag.Compact MeasureTheory
namespace OrderedIndex

variable {n d : ℕ} [NeZero n]

theorem factor_cost (U : Config n) (x : Site n) (p : Factor) :
    factorAt U x p ∈ room n p.1.weight := by
  obtain ⟨c | ⟨ds,b⟩, a⟩ := p
  · rw [factorAt, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (room_one _)
  · exact raise (by simp [Letter.weight]) (room_row _)

theorem word_cost (a : ℝ) (U : Config n) (x : Site n) (l : List Factor) :
    polyAt a U x (LatticeGap.word l) ∈ room n (wordWeight l) := by
  induction l with
  | nil =>
    rw [LatticeDag.Symmetry.word_nil, map_one]
    exact room_one _
  | cons p l ih =>
    rw [LatticeDag.Symmetry.word_cons, map_mul]
    have e : wordWeight (p :: l) = p.1.weight + wordWeight l := by simp [LatticeGap.wordWeight]
    rw [e]
    apply room_mul _ ih
    rw [polyAt, FreeAlgebra.lift_ι_apply]
    exact Submodule.smul_mem _ _ (factor_cost U x p)

theorem raw_cost (a : ℝ) (U : Config n) (x : Site n) {P : Raw} (h : P ∈ rawDim d) :
    polyAt a U x P ∈ room n d := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,_,e,rfl⟩ := h
    exact raise e (word_cost _ _ _ l)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem smear_cost {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) {V : Label}
    (h : V ∈ Label.dim d) (f : GoT.Test) (U : Config (tr.size i N)) :
    R.smear i N V f U ∈ room (tr.size i N) d := by
  simp only [Renormalization.smear, Finsupp.sum]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun γ _ => ?_)
  exact Submodule.smul_mem _ _ (raise (Nat.sub_le _ _) (raw_cost _ _ _ (R.ren_dim i N d V h γ).1))

end OrderedIndex

#print axioms OrderedIndex.factor_cost
#print axioms OrderedIndex.word_cost
#print axioms OrderedIndex.raw_cost
#print axioms OrderedIndex.smear_cost
