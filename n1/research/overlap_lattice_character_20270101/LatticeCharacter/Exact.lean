import LatticeCharacter.PhaseWord
import LatticeCharacter.ParityWord

/-! The difference vanishes at every cutoff except at total character minus one. Only the exact parity of the finite rule is used. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {tr : Trajectory} {R : Renormalization tr}
  {k : ℕ} {V : Fin k → Label} {z : Fin k → ℂ}

theorem twice (h : OneMap.Covariant R) (i N : ℕ) (f : Fin k → Test)
    (hv : ∀ j, lQuarter (V j) = z j • V j) :
    (∏ j, z j) * ((∏ j, z j) * R.corr i N V f) = R.corr i N V f := by
  have hh : ∀ j, lQuarter (lQuarter (V j)) = z j • lQuarter (V j) := by
    intro j
    exact (congrArg lQuarter (hv j)).trans (map_smul lQuarter _ _)
  have a := parity_word h i N (List.ofFn fun j => (V j,f j))
  rw [act_fn,act_fn,corrA_ofFn,corrA_ofFn,phase_word R i N _ f z hh,
    phase_word R i N _ f z hv] at a
  exact a

theorem exact_else (h : OneMap.Covariant R) (i N : ℕ) (f : Fin k → Test)
    (hv : ∀ j, lQuarter (V j) = z j • V j) (hz : (∏ j, z j) ≠ -1) :
    R.corr i N (fun j => lQuarter (V j)) f - R.corr i N V f = 0 := by
  rw [phase_word R i N V f z hv]
  have e : ((∏ j, z j) + 1) * ((∏ j, z j) * R.corr i N V f - R.corr i N V f) = 0 := by
    linear_combination twice h i N f hv
  exact (mul_eq_zero.mp e).resolve_left (fun a => hz (eq_neg_of_add_eq_zero_left a))

end LatticeCharacter

#print axioms LatticeCharacter.twice
#print axioms LatticeCharacter.exact_else
