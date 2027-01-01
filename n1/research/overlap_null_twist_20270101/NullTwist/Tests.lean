import NullTwist.Selection
import NullTwist.Separated

/-! Only the measured map at mass zero occurs here. Separate the original stencils before invoking the joint equality. -/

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

variable {tr : Trajectory} {A : Submodule ℂ Fam} {G : Set Label}
  {R : Renormalization tr} {P : Programme} {o : Ordered.Fields P}

def compatible (R : Renormalization tr) (G : Set Label) (A : Submodule ℂ Fam) : Prop :=
  ∀ W ∈ G, ∀ z, Root z →
    familyQuarter (fam R (project z W)) - z • fam R (project z W) ∈ radical tr A

theorem test_word (h : compatible R G A) (s : Stable A) (a : ∀ V ∈ seeds G, fam R V ∈ A)
    {k : ℕ} {V : Fin k → Label} {f : Fin k → GoT.Test} {z : Fin k → ℂ}
    (hf : Sp f) (hv : Pure G z V) (hz : ∏ j, z j ≠ 1) :
    Tiny fun i N => corrAO (atZero R) i N (packet V f) := by
  apply (separate_tiny R V hf).mpr
  refine one_character hf s (fun l => a _ ?_) (fun j => ?_) hz
  · obtain ⟨e,W,w,t⟩ := hv l
    exact ⟨z l,W,e,w,t⟩
  · obtain ⟨e,W,w,t⟩ := hv j
    rw [t]
    exact h W w _ e

theorem charge (h : compatible o.R0 G A) (s : Stable A) (a : ∀ V ∈ seeds G, fam o.R0 V ∈ A) :
    ChargeTwo P G (zeroWords o) := by
  intro y k _ V f z hf hv hz
  have ne : ∏ j, z j ≠ 1 := by rw [hz]; norm_num
  exact (test_word h s a hf hv ne).sub y.hp y.hc

theorem signed (h : compatible o.R0 G A) (s : Stable A) (a : ∀ V ∈ seeds G, fam o.R0 V ∈ A) :
    Relative o G :=
  relative_iff.mpr (charge h s a)

theorem physical {X : LatticeGap.Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr}
    (h : compatible o.R0 D.G A) (s : Stable A) (a : ∀ V ∈ seeds D.G, fam o.R0 V ∈ A)
    (ren : OneMap.Renorm X D)
    (contact : ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0)
    (many : ManyFieldsO (o.notes D)) (zero : MassZero X) : Invariant X lQuarter :=
  (invariant_ordered ren contact many zero).mpr (charge h s a)

end NullTwist

#print axioms NullTwist.test_word
#print axioms NullTwist.charge
#print axioms NullTwist.signed
#print axioms NullTwist.physical
