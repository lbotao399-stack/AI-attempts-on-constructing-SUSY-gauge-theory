import NullTwist.Sites
import NullTwist.AllMass

/-! The same exterior polynomials give exactly the same plain and ordered words, with the same scalar subtractions. This includes coincident points and all masses. -/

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

variable {tr : Trajectory} {R S : Renormalization tr}

def Equivalent (S R : Renormalization tr) : Prop :=
  ∀ V, same tr (fam S V) (fam R V)

theorem Equivalent.zero (h : Equivalent S R) :
    Equivalent (atZero S) (atZero R) := h

theorem Equivalent.fields (h : Equivalent S R) (i N : ℕ) (V : Label) (f : GoT.Test)
    (U : Config (tr.size i N)) :
    exterior _ (S.smear i N V f U) = exterior _ (R.smear i N V f U) :=
  same_smear tr i N (h V) f U

theorem Equivalent.plain (h : Equivalent S R) (z : ℕ → ℕ → Label → GoT.Test → ℂ) :
    wordVal S z = wordVal R z := by
  funext i N w
  apply expect_congr
  intro U
  apply product_congr
  rintro ⟨V,f⟩
  rw [map_sub,map_sub,h.fields]

theorem Equivalent.ordered (h : Equivalent S R) (z : ℕ → ℕ → Label → GoT.Test → ℂ) :
    wordO S z = wordO R z := by
  funext i N w
  apply expect_congr
  intro U
  apply product_congr
  rintro ⟨V,f⟩
  rw [map_sub,map_sub,order_congr (h.fields i N V f U)]

theorem Equivalent.plain_mean (h : Equivalent S R) (i N : ℕ) (V : Label) (f : GoT.Test) :
    LatticeGap.expect (tr.β i N) (tr.m i N) (S.smear i N V f) =
      LatticeGap.expect (tr.β i N) (tr.m i N) (R.smear i N V f) :=
  expect_congr _ _ (h.fields i N V f)

theorem Equivalent.ordered_mean (h : Equivalent S R) : meanO S = meanO R := by
  funext i N V f
  apply expect_congr
  exact fun U => order_congr (h.fields i N V f U)

theorem Equivalent.ordinary_corr (h : Equivalent S R) :
    LatticeGap.Xi.corrA S = LatticeGap.Xi.corrA R := by
  funext i N w
  rw [corrA_eq,corrA_eq,h.plain]
  simp_rw [h.plain_mean]

theorem Equivalent.ordered_corr (h : Equivalent S R) :
    corrAO S = corrAO R := by
  funext i N w
  rw [corrAO_eq,corrAO_eq,h.ordered_mean,h.ordered]

end NullTwist

#print axioms NullTwist.Equivalent.zero
#print axioms NullTwist.Equivalent.fields
#print axioms NullTwist.Equivalent.plain
#print axioms NullTwist.Equivalent.ordered
#print axioms NullTwist.Equivalent.plain_mean
#print axioms NullTwist.Equivalent.ordered_mean
#print axioms NullTwist.Equivalent.ordinary_corr
#print axioms NullTwist.Equivalent.ordered_corr
