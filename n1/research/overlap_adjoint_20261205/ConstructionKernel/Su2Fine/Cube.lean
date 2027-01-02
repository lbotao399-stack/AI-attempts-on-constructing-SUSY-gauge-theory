import Su2Fine.Neumann
import Su2Block.Collapse

/-! The four-dimensional cell inequality uses all three-point internal edges and exactly the factor 1/9 from the physical average. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def edge (f : Site 3 → ℂ) (μ : Fin 4) (u : Site 3) : ℝ :=
  if coord u μ = 2 then 0 else ‖f u - f (advance u μ)‖^2

theorem next_formula {I : Type} [Fintype I] (E : (I → ℂ) → ℝ) (z : Fin 3 × I → ℂ) :
    nextEnergy E z = (∑ j : Fin 3, ∑ i : I,
      if j = 2 then 0 else ‖z (j,i) - z (j+1,i)‖^2) + ∑ j, E fun i => z (j,i) := by
  rw [nextEnergy]
  congr 1
  exact Finset.sum_comm

theorem four_directions (f : Site 3 → ℂ) :
    nextEnergy (nextEnergy (nextEnergy line)) f = ∑ μ, ∑ u, edge f μ u := by
  simp only [next_formula,line,Finset.sum_add_distrib,Fin.sum_univ_four,
    Site,Fintype.sum_prod_type,add_assoc]
  rfl

theorem cube_bound (f : Site 3 → ℂ) :
    (∑ u, ‖f u‖^2) ≤ ‖(1/9:ℂ) * ∑ u, f u‖^2 + ∑ μ, ∑ u, edge f μ u := by
  have h := tensor (tensor (tensor line_bound)) f
  rw [← four_directions,norm_mul,mul_pow]
  apply h.trans_eq
  have hc : Fintype.card (Site 3) = 81 := by simp [Site]
  change ‖∑ u, f u‖^2 / (Fintype.card (Site 3):ℝ) + _ = _
  rw [hc]
  norm_num
  ring

theorem collapse_entry (f : Test (Slot (n*3))) (i : Slot n) :
    (collapse n *ᵥ f) i = (1/9:ℂ) * ∑ u, f (slotCells n (i,u)) := by
  rw [Matrix.mulVec,dotProduct,← (slotCells n).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_eq_single i]
  · simp only [collapse,home_slot,ite_true,Finset.mul_sum]
  intro j hj
  simp [collapse,home_slot,hj.symm]

def internal (f : Test (Slot (n*3))) (μ : Fin 4) : ℝ :=
  ∑ i : Slot n, ∑ u, edge (fun w => f (slotCells n (i,w))) μ u

theorem all_cells (f : Test (Slot (n*3))) :
    len f^2 ≤ len (collapse n *ᵥ f)^2 + ∑ μ, internal f μ := by
  rw [len_sq,len_sq,← (slotCells n).sum_comp,Fintype.sum_prod_type]
  simp only [collapse_entry,internal]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun μ (i : Slot n) =>
    ∑ u, edge (fun w => f (slotCells n (i,w))) μ u),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => cube_bound (fun w => f (slotCells n (i,w))))

end XuGap.Su2Construction.Fine
end
