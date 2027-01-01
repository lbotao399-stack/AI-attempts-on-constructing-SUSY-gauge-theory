import OriginalActualPhysicalFlatCellCore851
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalFlatSymbolEntry851 MeasureTheory
open scoped BigOperators
theorem actualOrdinaryEllBoxEq432:
    physicalMomentumBox=Set.Icc (fun _ : Fin 4=>-Real.pi) (fun _ : Fin 4=>Real.pi):=by
  ext p
  constructor
  · intro hp
    exact ⟨fun i=>(hp i).1,fun i=>(hp i).2⟩
  · intro hp i
    exact ⟨hp.1 i,hp.2 i⟩

theorem actualOrdinaryEllBoxVolume432:
    (volume physicalMomentumBox).toReal=(2*Real.pi)^4:=by
  rw [actualOrdinaryEllBoxEq432,Real.volume_Icc_pi_toReal]
  · simp [Finset.prod_const]
    ring
  · intro i
    linarith [Real.pi_pos]

theorem actualOrdinaryEllBoxFinite432:
    volume physicalMomentumBox<⊤:=by
  rw [actualOrdinaryEllBoxEq432,Real.volume_Icc_pi]
  simp [Finset.prod_const]


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllBoxVolume432
