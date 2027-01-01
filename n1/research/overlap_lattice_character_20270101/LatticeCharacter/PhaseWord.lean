import LatticeCharacter.Projection
import LatticeDag.XiSymmetry

/-! Scale each slot of a centred finite word independently. The fields need not be distinct. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
  {k : ℕ} (V : Fin k → Label) (f : Fin k → Test)

def multilinear : MultilinearMap ℂ (fun _ : Fin k => Label) ℂ :=
  MultilinearMap.mk' (fun v => R.corr i N v f)
    (fun v a x y => corr_add_left R i N v f a x y)
    (fun v a c x => corr_smul_left R i N v f a c x)

theorem phase_word (z : Fin k → ℂ) (h : ∀ j, lQuarter (V j) = z j • V j) :
    R.corr i N (fun j => lQuarter (V j)) f = (∏ j, z j) * R.corr i N V f := by
  simp_rw [h]
  exact (multilinear R i N f).map_smul_univ z V

end LatticeCharacter

#print axioms LatticeCharacter.phase_word
