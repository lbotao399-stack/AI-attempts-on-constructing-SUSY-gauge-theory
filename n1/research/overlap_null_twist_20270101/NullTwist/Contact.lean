import NullTwist.Separated

/-! Carry separated centered readings across the actual contact comparison. The limit in the cutoff may start at a period depending on the word. -/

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

variable {tr : Trajectory} {R : Renormalization (massless tr)}
    {S : Renormalization tr} {k : ℕ} {f : Fin k → GoT.Test}

def linked (R : Renormalization (massless tr)) (S : Renormalization tr) : Prop :=
  Ordered.Near tr (LatticeGap.Xi.corrA R) (corrAO (atZero S))

theorem actual {P : Programme} {D : BoundsSplit.Notes P.tr} {o : Ordered.Fields P}
    {X : LatticeGap.Xi.Auxiliary P}
    (ren : OneMap.Renorm X D)
    (contact : ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0)
    (many : ManyFieldsO (o.notes D)) : linked (atZero X.R0) o.R0 :=
  near_ordered ren contact many

theorem linked.error (h : linked R S) (V : Fin k → Label) (hf : Sp f) :
    Tiny fun i N => R.corr i N V f - corrAO (atZero S) i N (packet V f) := by
  have q : SepA (tests (packet V f)) := (sepA_tests (fun j => (V j,f j))).mpr hf
  intro ε he
  filter_upwards [h (packet V f) q] with i hi
  filter_upwards [Metric.tendsto_nhds.1 hi ε he] with N hn
  rw [dist_zero_right,show LatticeGap.Xi.corrA R i N (packet V f) = R.corr i N V f from
    corrA_ofFn R i N V f] at hn
  exact hn

theorem linked.test_iff (h : linked R S) (V : Fin k → Label) (hf : Sp f) :
    (Tiny fun i N => R.corr i N V f) ↔
      Tiny fun i N => moment tr i N f (fun j => fam S (V j)) := by
  rw [← separate_tiny S V hf]
  have t := h.error V hf
  exact ⟨fun a => (a.add t.neg).congr (by intros;ring),
    fun a => (a.add t).congr (by intros;ring)⟩

end NullTwist

#print axioms NullTwist.actual
#print axioms NullTwist.linked.error
#print axioms NullTwist.linked.test_iff
