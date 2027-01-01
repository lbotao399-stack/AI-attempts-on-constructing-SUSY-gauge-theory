import FittedMoments.Comparison

/-! The finite list is fixed by the word before choosing any period or cutoff. The diagonal family uses just one mixed scalar per odd order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

variable {tr : Trajectory} {i j k l : ℕ}

def Diagonal (tr : Trajectory) : Prop :=
  ∀ j : ℕ, Odd j → ∀ᶠ i in atTop, Swift tr (fun N => adjacent (regulator tr i N) j j)

theorem diagonal_of_pairs (p : Pairs tr) : Diagonal tr := by
  intro j o
  filter_upwards [p j (6*j)] with i h
  obtain ⟨l,m,b,t⟩ := h
  exact lower_order o m (by omega) le_rfl (swift_mixed_iff.mp t)

theorem fixed_order (p : Diagonal tr) (j k : ℕ) (o : Odd j) :
    ∀ᶠ i in atTop, Swift tr (fun N => mixed (regulator tr i N) j k) := by
  let l := 2*(j+k)+1
  have e : Odd l := ⟨_,rfl⟩
  filter_upwards [p l e] with i h
  exact swift_mixed_iff.mpr (lower_order o e (by unfold l; omega) (by unfold l; omega) h)

theorem pairs_of_diagonal (p : Diagonal tr) : Pairs tr := by
  intro k b
  filter_upwards [fixed_order p (cover b) k (odd_cover b)] with i h
  exact ⟨cover b,odd_cover b,(cover_iff (odd_cover b)).mpr le_rfl,h⟩

theorem pairs_iff (tr : Trajectory) : Pairs tr ↔ Diagonal tr :=
  ⟨diagonal_of_pairs,pairs_of_diagonal⟩

theorem fast (p : Diagonal tr) : Fast tr := by
  intro j o
  filter_upwards [p j o] with i h
  exact swift_smaller h (Eventually.of_forall fun _ => odd_le _ _ j)

end FittedMoments

#print axioms FittedMoments.diagonal_of_pairs
#print axioms FittedMoments.fixed_order
#print axioms FittedMoments.pairs_of_diagonal
#print axioms FittedMoments.pairs_iff
#print axioms FittedMoments.fast
