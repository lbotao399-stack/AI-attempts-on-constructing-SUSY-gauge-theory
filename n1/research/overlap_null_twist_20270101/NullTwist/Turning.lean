import NullTwist.Array

/-! Invariance of the full ordered expression, even when the underlying test stencils intersect. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable (tr : Trajectory) (i N : ℕ) {k : ℕ}
    (f : Fin k → GoT.Test) (F : Fin k → Fam)

theorem list_turn {n : ℕ} [NeZero n] (x : List (Insertion n)) :
    (x.map rotated).prod = rotated x.prod := by
  induction x with
  | nil => funext U; simp [rotated]
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,List.prod_cons,ih]
    funext U
    exact (map_mul (twist n Complex.I) (a U) (l.prod U)).symm

theorem word_turn :
    word tr i N f (fun j => familyQuarter (F j)) = rotated (word tr i N f F) := by
  rw [word, word, MultilinearMap.mkPiAlgebraFin_apply, MultilinearMap.mkPiAlgebraFin_apply,
      ← list_turn, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  exact read_turn tr i N (F j) (f j)

theorem moment_turn :
    moment tr i N f (fun j => familyQuarter (F j)) = moment tr i N f F := by
  rw [moment_eq, moment_eq, word_turn, LatticeLinks.invariant]

theorem turn_four (x : Fam) : familyQuarter (familyQuarter (familyQuarter (familyQuarter x))) = x := by
  rw [family_square (familyQuarter _), family_square]
  funext i N
  ext γ
  exact par_par _

theorem moment_scale (z : Fin k → ℂ) :
    moment tr i N f (fun j => z j • F j) = (∏ j, z j) * moment tr i N f F := by
  exact (moment tr i N f).map_smul_univ z F

end NullTwist

#print axioms NullTwist.list_turn
#print axioms NullTwist.word_turn
#print axioms NullTwist.moment_turn
#print axioms NullTwist.turn_four
#print axioms NullTwist.moment_scale
