import NullTwist.Readings
import LatticeCharacter.Inputs

/-! Transport the data about systems of words and named theories without any change of physical labels, limit theories, insertion points or scalar terms. -/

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

open LatticeOpen LatticeDag.Construct LatticeDag.Split
open LatticeDag.NameList
variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
    {n : Names} {o v : Ordered.Fields P} {X : LatticeGap.Xi.Auxiliary P}

structure Preserves (v o : Ordered.Fields P) : Prop where
  mass : Equivalent v.R o.R
  zero : Equivalent v.R0 o.R0
  scalar : v.z = o.z
  scalar0 : v.z0 = o.z0

theorem Preserves.words (e : Preserves v o) {G} (h : LatticeOpen.Words P op v G) :
    LatticeOpen.Words P op o G := by
  refine ⟨?_,h.smooth⟩
  have w := h.words
  unfold SeparatedWordsO at w
  rw [e.mass.ordered_corr] at w
  exact w

theorem Preserves.models (e : Preserves v o) {G t} (h : Theories P op n v G t) :
    Theories P op n o G t :=
  ⟨e.words h.toWords,h.chosen,h.named,h.supplied⟩

theorem Preserves.rotation (e : Preserves v o) (h : WordRotationO P o.R (opsOf op)) :
    WordRotationO P v.R (opsOf op) := by
  unfold WordRotationO
  rw [e.mass.ordered_corr]
  exact h

theorem Preserves.ward (e : Preserves v o) (h : WardBesideHalf P o.R n) :
    WardBesideHalf P v.R n := by
  unfold WardBesideHalf FluxIsVariation Ordered.flux
  rw [e.mass.ordered_corr]
  exact h

theorem Preserves.many (e : Preserves v o) (h : ManyFieldsO (o.notes D)) :
    ManyFieldsO (v.notes D) := by
  simp only [ManyFieldsO,Ordered.Fields.notes,Ordered.swap,e.scalar0,
    e.zero.zero.ordered] at h ⊢
  exact h

theorem Preserves.reflection (e : Preserves v o) (h : ReflectionPositiveO (o.notes D)) :
    ReflectionPositiveO (v.notes D) := by
  simp only [ReflectionPositiveO,Ordered.Fields.notes,Ordered.swap,e.scalar0,
    e.zero.zero.ordered] at h ⊢
  exact h

theorem Preserves.test (e : Preserves v o) (h : ChargeTwo P D.G (zeroWords o)) :
    ChargeTwo P D.G (zeroWords v) := by
  unfold zeroWords
  rw [e.zero.zero.ordered_corr]
  exact h

end NullTwist

#print axioms NullTwist.Preserves.words
#print axioms NullTwist.Preserves.models
#print axioms NullTwist.Preserves.rotation
#print axioms NullTwist.Preserves.ward
#print axioms NullTwist.Preserves.many
#print axioms NullTwist.Preserves.reflection
#print axioms NullTwist.Preserves.test
