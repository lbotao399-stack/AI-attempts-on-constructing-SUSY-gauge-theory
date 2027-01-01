import LatticeCharacter.Test
import LatticeCharacter.PhaseWord
import LatticeCharacter.ParityWord
import LatticeCharacter.Descend

/-! Necessity for the specified character. The sign in total character two gives the inverse factor minus one half. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {P : Programme} {G : Set Label} {X : Xi.Auxiliary P}

def Residual (P : Programme) : Prop :=
  ∀ (s : Selection P.R) (w : Word Label), SepA (tests w) →
    Tiny fun i N => corrA P.R (s.p i) (s.c N) (act w) - corrA P.R (s.p i) (s.c N) w

theorem residual_iff (zero : MassZero X) : Residual P ↔ Invariant X lQuarter := by
  constructor
  · intro h s w hw
    have y := zero s (act w) (by rwa [act_tests])
    refine ((y.add (h s w hw)).add (zero s w hw).neg).congr fun i N => ?_
    unfold act
    ring
  · intro h s w hw
    have y := zero s (act w) (by rwa [act_tests])
    refine ((y.neg.add (h s w hw)).add (zero s w hw)).congr fun i N => ?_
    unfold act
    ring

theorem necessary (h : Residual P) : ChargeTwo P G (corrA P.R) := by
  intro s k _ V f z hf hv hz
  have d := h s (List.ofFn fun j => (V j,f j)) ((sepA_tests _).mpr hf)
  refine (Split.Tiny.smul d (-1/2)).congr fun i N => ?_
  rw [act_fn,corrA_ofFn,corrA_ofFn,phase_word _ _ _ V f z hv.eigenvalues,hz]
  ring

end LatticeCharacter

#print axioms LatticeCharacter.residual_iff
#print axioms LatticeCharacter.necessary
