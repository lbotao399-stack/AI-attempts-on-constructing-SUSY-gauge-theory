import NullTwist.Invariant
import NullTwist.Replace

/-! Quarter eigenvectors modulo the separated zero class obey the full charge rule. No iterated limit of the individual measurements is assumed. -/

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

variable {tr : Trajectory} {k : ℕ} {f : Fin k → GoT.Test}
    {A : Submodule ℂ Fam} {F : Fin k → Fam} {z : Fin k → ℂ}

theorem weighted (hf : Sp f) (a : ∀ l, F l ∈ A) (b : ∀ l, familyQuarter (F l) ∈ A)
    (e : ∀ j, familyQuarter (F j) - z j • F j ∈ radical tr A) :
    Tiny fun i N => (1 - ∏ j, z j) * moment tr i N f F := by
  have u := replace_all (tr := tr) (F := fun j => familyQuarter (F j))
    (G := fun j => z j • F j) hf b (fun l => A.smul_mem _ (a l)) e
  refine u.congr fun i N => ?_
  rw [moment_turn, moment_scale, sub_mul, one_mul]

theorem nontrivial (hf : Sp f) (a : ∀ l, F l ∈ A) (b : ∀ l, familyQuarter (F l) ∈ A)
    (e : ∀ j, familyQuarter (F j) - z j • F j ∈ radical tr A) (h : ∏ j, z j ≠ 1) :
    Tiny fun i N => moment tr i N f F := by
  refine (Split.Tiny.smul (weighted hf a b e) ((1 - ∏ j, z j)⁻¹)).congr fun i N => ?_
  exact inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm h)) _

theorem one_character (hf : Sp f) (s : Stable A) (a : ∀ l, F l ∈ A)
    (e : ∀ j, familyQuarter (F j) - z j • F j ∈ radical tr A) (h : ∏ j, z j ≠ 1) :
    Tiny fun i N => moment tr i N f F :=
  nontrivial hf a (fun l => s _ (a l)) e h

end NullTwist

#print axioms NullTwist.weighted
#print axioms NullTwist.nontrivial
#print axioms NullTwist.one_character
