import XuGap.CompactScale
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
noncomputable section
open MeasureTheory
namespace XuGap
theorem actualSplitPosition_measurePreserving:
    MeasurePreserving splitPosition (volume:Measure Momentum) ((volume:Measure ℝ).prod (volume:Measure Spatial)):=by
  let h1:=PiLp.volume_preserving_equiv (Fin 4)
  let h2:=volume_preserving_piFinSuccAbove (fun _:Fin 4=>ℝ) (0:Fin 4)
  let h3:MeasurePreserving (fun p:ℝ×(Fin 3→ℝ)=>(p.1,(WithLp.equiv 2 (Fin 3→ℝ)).symm p.2))
    ((volume:Measure ℝ).prod (volume:Measure (Fin 3→ℝ))) ((volume:Measure ℝ).prod (volume:Measure Spatial)) :=
    (MeasurePreserving.id (volume:Measure ℝ)).prod (PiLp.volume_preserving_equiv_symm (Fin 3))
  exact h3.comp (h2.comp h1)
#print axioms XuGap.actualSplitPosition_measurePreserving
end XuGap
