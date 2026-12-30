import SelectedSector.CellSelected
import SelectedSector.SmallMesh
import LatticeMove.Grid

/-! Translate the original product by a cell displacement. The scalar vanishes for odd generators. The Haar and Berezin change of variables is LatticeMove.wordVal_translate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

variable {j l q : ℕ} {D : Notes (fam.tr x)} {𝓥 : Finset Label} {δ : ℝ}

theorem smallSide_moves (mesh : Lattices fam j l)
    (hc : StrictMono c) (hδ : 0 < δ)
    (hz : ∀ V ∈ 𝓥, ∀ N f, D.z i N V f = 0) :
    cellMoves D i 𝓥 δ (smallSide q) c := by
  intro u w lab ha v hb
  filter_upwards [hc.tendsto_atTop.eventually (smallSide_sites mesh x q)] with n hn
  obtain ⟨k,hk⟩ := hn
  have e : v = LatticeMove.latticeVec (massless (fam.tr x)) (c n)
      (fun μ => k * u (μ + 1)) :=
    LatticeMove.gridVec_eq { D with a₀ := smallSide q } hk u
  rw [e]
  refine LatticeMove.wordVal_translate D.R D.z i (c n) _ w
    (fun p hp => LatticeMove.inBox_of_inside hδ ha hp) (fun p hp => ?_) (fun p hp => ?_)
  · rw [←e]
    exact LatticeMove.inBox_of_inside hδ hb (List.mem_map_of_mem (f := shiftM v) hp)
  · rw [hz _ (lab p hp),hz _ (lab p hp)]

#print axioms XuGap.SelectedSector.smallSide_moves
end XuGap.SelectedSector
