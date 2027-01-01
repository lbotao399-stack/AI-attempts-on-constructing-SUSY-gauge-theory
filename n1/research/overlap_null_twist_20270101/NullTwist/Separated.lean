import NullTwist.Array

/-! The simultaneous product agrees with the field by field prescription once the actual stencils are disjoint. -/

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

variable {tr : Trajectory} {k : ℕ} (R : Renormalization tr)
    (V : Fin k → Label) {f : Fin k → GoT.Test}

theorem as_product (i N : ℕ) (f : Fin k → GoT.Test) :
    word tr i N f (fun j => fam R (V j)) =
      product (regulator tr i N) (smearList R i N (packet V f)) := by
  rw [word,MultilinearMap.mkPiAlgebraFin_apply, list_eq, product, List.map_ofFn]
  rfl

theorem separate (hf : Sp f) : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    corrAO (atZero R) i N (packet V f) = moment tr i N f (fun j => fam R (V j)) := by
  obtain ⟨d,hc⟩ := word_dimension (packet V f)
  have e : SepA (tests (packet V f)) := (sepA_tests (fun j => (V j,f j))).mpr hf
  obtain ⟨δ,hd,_,hp,hi⟩ := sepA_inside tr e 1 one_pos
  filter_upwards [hi] with i hw
  filter_upwards [eventually_small tr d hd] with N hs
  rw [moment_eq,as_product,original_means R hd hw hp hs hc]

theorem separate_tiny (hf : Sp f) :
    (Tiny fun i N => corrAO (atZero R) i N (packet V f)) ↔
    Tiny fun i N => moment tr i N f (fun j => fam R (V j)) :=
  tiny_iff (separate R V hf)

end NullTwist

#print axioms NullTwist.as_product
#print axioms NullTwist.separate
#print axioms NullTwist.separate_tiny
