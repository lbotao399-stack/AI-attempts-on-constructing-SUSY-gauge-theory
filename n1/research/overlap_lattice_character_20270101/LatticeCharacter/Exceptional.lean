import LatticeCharacter.Test
import LatticeCharacter.Exact
import LatticeCharacter.One

/-! Reduce the comparison at the residual mass to the sole exceptional total character and to words of length at least two. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {P : Programme} {G : Set Label} {k : ℕ} {V : Fin k → Label}
  {f : Fin k → Test} {z : Fin k → ℂ}

def Difference (P : Programme) (s : Selection P.R) (f : Fin k → Test)
    (V : Fin k → Label) : Prop :=
  Tiny fun i N => P.R.corr (s.p i) (s.c N) (fun j => lQuarter (V j)) f -
    P.R.corr (s.p i) (s.c N) V f

theorem exceptional (h : ChargeTwo P G (corrA P.R)) (s : Selection P.R) (hf : Sp f)
    (hv : Pure G z V) (hz : (∏ j, z j) = -1) :
    Tiny fun i N => P.R.corr (s.p i) (s.c N) V f := by
  by_cases h₂ : 2 ≤ k
  · simpa only [corrA_ofFn] using h s k h₂ V f z hf hv hz
  have hn : k ≠ 0 := by
    intro e
    subst k
    norm_num at hz
  exact Split.Tiny.zero.congr fun i N => (one_slot (P := P) _ _ _ _ (by omega : k = 1)).symm

theorem difference_seeds (cov : OneMap.Covariant P.R) (h : ChargeTwo P G (corrA P.R))
    (s : Selection P.R) (hf : Sp f) (hv : ∀ j, V j ∈ seeds G) : Difference P s f V := by
  obtain ⟨z,ez⟩ := pure_seeds hv
  by_cases hz : (∏ j, z j) = -1
  · refine (Split.Tiny.smul (exceptional h s hf ez hz) (-2)).congr fun i N => ?_
    rw [phase_word _ _ _ V f z ez.eigenvalues,hz]
    ring
  · exact Split.Tiny.zero.congr fun i N => (exact_else cov _ _ f ez.eigenvalues hz).symm

end LatticeCharacter

#print axioms LatticeCharacter.exceptional
#print axioms LatticeCharacter.difference_seeds
