import FrameRotations.Window
import FrameRotations.Readout

/-! The reference column is independent of the input weight and the component under test. Relative convergence preserves every stationary column. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {C : Coordinates T} {F : Frame freeM T}

theorem of_native (h : F.Free3) : Window (forget F) := by
  intro α N j
  let x := Module.finBasis ℂ (freeM.X N) j
  obtain ⟨y,e,t⟩ := h.δb α N id _ _ tendsto_id (F.lift N id x)
  let v (i) := factor (forget F) i / F.c i
  refine ⟨fun i => v i • y i,Eventually.of_forall fun i => ?_,?_⟩
  · change v i • (y i : T.L) = _
    rw [e,smul_smul]
    simp only [id_eq,v,div_mul_cancel₀ _ (h.c_ne _)]
    rfl
  · have p := (relative h).smul t
    rw [one_smul] at p
    simp only [forget,map_smul]
    exact p

end FrameRotations

#print axioms FrameRotations.of_native
