import Su2Fine.TreeError
import Su2Fine.Cube

/-! Use the actual shifted transport on boundary edges and the endpoint frame on interior edges. The resulting block shift has one receiving site per row. -/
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

open SeaRoots
variable [NeZero n] (U : Config (n*3)) (μ : Fin 4)

theorem error_nonneg (μ : Fin 4) : 0 ≤ error μ := by
  fin_cases μ
  · exact div_nonneg (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 60)
  · exact div_nonneg (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 60)
  · exact div_nonneg (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 60)
  exact le_rfl

def carried (y : Site (n*3)) :=
  fiberColor (adMatrix (transport U y)) * shiftFiber U μ y

def compared (y : Site (n*3)) :=
  if coord ((cells n).symm y).2 μ = 2 then carried U μ y
  else fiberColor (adMatrix (transport U (advance y μ)))

def compareShift := blockShift (advancePerm μ) (compared U μ)

theorem carried_shift :
    frame (transport U) * shift U μ = blockShift (advancePerm μ) (carried U μ) := by
  rw [frame,shift_block,blockShift_mul]
  rfl

theorem compare_norm {β : ℝ} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    ‖frame (transport U) * shift U μ - compareShift U μ‖ ≤ error μ := by
  rw [carried_shift,compareShift,blockShift_sub]
  apply blockShift_norm_le _ _ _ (error_nonneg _)
  intro y
  obtain ⟨⟨x,u⟩,rfl⟩ := (cells n).surjective y
  rw [compared,Equiv.symm_apply_apply]
  split
  · rw [sub_self,norm_zero]; exact error_nonneg _
  next hu =>
    rw [carried,shiftFiber,(inside x u μ hu).2,one_smul,(inside x u μ hu).1,transport_tree,
      transport_tree,fiberColor_mul,← adjoint_mul,← fiberColor_sub]
    exact (fiberColor_norm_le _).trans (tree_error h x μ u hu)

theorem compared_entry (v : Test (Slot (n*3))) (i : Slot n) (u : Site 3)
    (hu : coord u μ ≠ 2) :
    (compareShift U μ *ᵥ v) (slotCells n (i,u)) =
      (frame (transport U) *ᵥ v) (slotCells n (i,advance u μ)) := by
  change (compareShift U μ *ᵥ v) (cells n (i.1,u),i.2) =
    (frame (transport U) *ᵥ v) (cells n (i.1,advance u μ),i.2)
  rw [compareShift,blockShift_mulVec,compared,Equiv.symm_apply_apply,if_neg hu,
    frame,blockShift_mulVec,← (inside i.1 u μ hu).1]
  rfl

theorem internal_le (v : Test (Slot (n*3))) :
    internal (frame (transport U) *ᵥ v) μ ≤ len ((frame (transport U) - compareShift U μ) *ᵥ v)^2 := by
  rw [len_sq,← (slotCells n).sum_comp,Fintype.sum_prod_type,internal]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => ?_
  rw [edge]
  split
  · exact sq_nonneg _
  next hu =>
    rw [Matrix.sub_mulVec,Pi.sub_apply,compared_entry U μ v i u hu]

end XuGap.Su2Construction.Fine
end
