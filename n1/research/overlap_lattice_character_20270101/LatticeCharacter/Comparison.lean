import LatticeCharacter.Test
import LatticeDag.Ordered.Large

/-! Exchange two arrays of means on the same selected trajectory. No density bound is required on words outside the charge-two test. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {P : Programme} {G : Set Label} {F H : ℕ → ℕ → Word Label → ℂ}

theorem change_array (b : ∀ (s : Selection P.R) (w : Word Label), SepA (tests w) →
    Tiny fun i N => F (s.p i) (s.c N) w - H (s.p i) (s.c N) w) :
    ChargeTwo P G F ↔ ChargeTwo P G H := by
  constructor
  · intro h s k hk V f z hf hv hz
    have e := b s (List.ofFn fun j => (V j,f j)) ((sepA_tests _).mpr hf)
    refine ((h s k hk V f z hf hv hz).add e.neg).congr fun i N => ?_
    ring
  · intro h s k hk V f z hf hv hz
    have e := b s (List.ofFn fun j => (V j,f j)) ((sepA_tests _).mpr hf)
    refine ((h s k hk V f z hf hv hz).add e).congr fun i N => ?_
    ring

theorem change_near (b : Ordered.Near P.tr F H) : ChargeTwo P G F ↔ ChargeTwo P G H :=
  change_array (fun s _ hw => b.tiny s hw)

end LatticeCharacter

#print axioms LatticeCharacter.change_array
#print axioms LatticeCharacter.change_near
