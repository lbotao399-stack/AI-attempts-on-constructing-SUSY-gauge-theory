import LatticeCharacter.Extend
import LatticeCharacter.Necessary

/-! At the residual mass the separated comparison is equivalent to the charge-two generator test. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {P : Programme} {G : Set Label} {X : Xi.Auxiliary P}

theorem residual_of_test (cov : OneMap.Covariant P.R) (span : Submodule.span ℂ G = ⊤)
    (h : ChargeTwo P G (corrA P.R)) : Residual P := by
  intro s w hw
  let V := fun j : Fin w.length => (w.get j).1
  let f := fun j : Fin w.length => (w.get j).2
  have hsp : Sp f := (sepA_tests w.get).mp (by rwa [List.ofFn_get])
  have e : w = List.ofFn (fun j => (V j,f j)) := (List.ofFn_get w).symm
  refine (extend_difference cov span h s f hsp V).congr fun i N => ?_
  conv_rhs => rw [e,act_fn,corrA_ofFn,corrA_ofFn]

theorem invariant_iff (cov : OneMap.Covariant P.R) (span : Submodule.span ℂ G = ⊤)
    (zero : MassZero X) : Invariant X lQuarter ↔ ChargeTwo P G (corrA P.R) :=
  (residual_iff zero).symm.trans ⟨necessary,residual_of_test cov span⟩

end LatticeCharacter

#print axioms LatticeCharacter.residual_of_test
#print axioms LatticeCharacter.invariant_iff
