import NullTwist.Transfer
import NullTwist.Kernel
import NullTwist.Tests

/-! Use an ordinary label for a turned slot up to exterior equality. Only the original range is needed for all the spectator slots. The label need not be unique. -/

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

variable {tr : Trajectory} {R : Renormalization (massless tr)} {S : Renormalization tr}
    {G : Set Label} {k : ℕ} {f : Fin k → GoT.Test} {V : Fin k → Label} {z : Fin k → ℂ}

def represents (R : Renormalization (massless tr)) (S : Renormalization tr) (G : Set Label) :
    Prop :=
  ∀ W ∈ G, ∀ c, Root c → ∃ L,
    same tr (fam S L) (familyQuarter (fam S (project c W))) ∧
    fam R (L - c • project c W) ∈ OneMap.null (massless tr) (LinearMap.range (fam R))

theorem linked.represented (h : linked R S) (p : represents R S G)
    (hf : Sp f) (hv : Pure G z V) (hz : ∏ j, z j ≠ 1) :
    Tiny fun i N => corrAO (atZero S) i N (packet V f) := by
  have a (j : Fin k) : ∃ L,
      same tr (fam S L) (familyQuarter (fam S (V j))) ∧
      fam R (L - z j • V j) ∈ OneMap.null (massless tr) (LinearMap.range (fam R)) := by
    obtain ⟨e,W,w,t⟩ := hv j
    rw [t]
    exact p _ w _ e
  choose L e g using a
  let A := LinearMap.range (fam S)
  have d (j : Fin k) : fam S (L j) - z j • fam S (V j) ∈ radical tr A := by
    simpa only [map_sub,map_smul] using h.into_ordered (g j)
  have b := replace_all hf (fun j => show fam S (L j) ∈ A from ⟨_,rfl⟩)
    (fun j => A.smul_mem (z j) (show fam S (V j) ∈ A from ⟨_,rfl⟩)) d
  apply (separate_tiny S V hf).mpr
  refine (Split.Tiny.smul b ((1 - ∏ j, z j)⁻¹)).congr fun i N => ?_
  have t (x y : ℂ) : x - y * x = (1 - y) * x := by ring
  rw [same_moment (F := fun j => fam S (L j))
    (G := fun j => familyQuarter (fam S (V j))) e, moment_turn, moment_scale, t]
  exact inv_mul_cancel_left₀ (sub_ne_zero.mpr (Ne.symm hz)) _

theorem lifted_charge {P : Programme} {D : BoundsSplit.Notes P.tr} {o : Ordered.Fields P}
    {X : LatticeGap.Xi.Auxiliary P}
    (ren : OneMap.Renorm X D)
    (contact : ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0)
    (many : ManyFieldsO (o.notes D))
    (p : represents (atZero X.R0) o.R0 D.G) : ChargeTwo P D.G (zeroWords o) := by
  intro s k _ V f z hf hv hz
  have ne : ∏ j, z j ≠ 1 := by rw [hz]; norm_num
  exact ((actual ren contact many).represented p hf hv ne).sub s.hp s.hc

end NullTwist

#print axioms NullTwist.linked.represented
#print axioms NullTwist.lifted_charge
