import FrameRotations.Recover
import FrameRotations.Mirror

/-! A single component of the dotted variation suffices. The physical spin relation is the one obtained from the Ward data, before using a full frame. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {C : Coordinates T} {F : Frame freeM T}

theorem undo_free (N : ℕ) (x : freeM.X N) :
    freeM.rot (N+1) exchange⁻¹ (freeM.δb N 1 (freeM.rot N exchange x)) =
      freeM.δb N 0 x := by
  rw [← exchange_free,← free_mul,inv_mul_cancel,free_one]

theorem undo_label (p : Charges.ChargeSpinT T) (c : ℂ) (x : T.L) :
    T.rot exchange⁻¹ (c • T.δb 1 (T.rot exchange x)) = c • T.δb 0 x := by
  rw [map_smul,← exchange_label p,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]
  rfl

theorem opposite {l : LabelRotations T} (p : Charges.ChargeSpinT T)
    (r : Rotations l (measured C)) (h : Component C 1) : Component C 0 := by
  intro N j
  let x := Module.finBasis ℂ (freeM.X N) j
  have a := limit_of_two r exchange N id _ _ tendsto_id ((measured C).lift N id x)
  have b := h.move N id _ _ tendsto_id a
  have c := limit_of_two r exchange⁻¹ (N+1) id _ _ tendsto_id b
  rw [undo_free] at c
  obtain ⟨u,e,t⟩ := c
  refine ⟨u,Eventually.of_forall fun i => ?_,t⟩
  exact (e i).trans (undo_label p _ _)

theorem single {l : LabelRotations T} (p : Charges.ChargeSpinT T)
    (r : Rotations l (measured C)) (h : Component C 1) : Window C := by
  intro α
  fin_cases α
  · exact opposite p r h
  · exact h

end FrameRotations

#print axioms FrameRotations.undo_free
#print axioms FrameRotations.undo_label
#print axioms FrameRotations.opposite
#print axioms FrameRotations.single
