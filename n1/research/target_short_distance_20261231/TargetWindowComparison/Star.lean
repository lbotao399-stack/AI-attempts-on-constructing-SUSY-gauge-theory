import TargetWindowComparison.Lattice
import TargetShortDistance.Physical

/-! Intertwining of the target adjoint and the literal normalized coordinate maps. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {o' : Ops Label} {s : Scales} {m : ℕ}

def idLabel : Label →ₗ[ℂ] Label := LinearMap.id

theorem normalized_map (a : Running s) (j : Label →ₗ[ℂ] V) (n : ℕ)
    (u : Bool) (i : Fin 2) : j (normalized a idLabel n u i) = normalized a j n u i := by
  simp only [normalized,literal,idLabel,LinearMap.id_apply,map_sum,map_smul]

theorem cross_map (h : TargetLabels o o' j) (U W : Fin 2 → Label) (r t : IJ) :
    (fun i => j (cross o' U W r t i)) = cross o (j ∘ U) (j ∘ W) r t := by
  funext i
  fin_cases i
  · exact h.star _
  · exact h.star _
  · rfl
  · rfl

theorem extended_map (h : TargetLabels o o' j) (v u : Fin m → Label) :
    (fun i => j (extended o' v u i)) = extended o (j ∘ v) (j ∘ u) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simp only [extended,join,Fin.append_left,Function.comp_apply,h.star]
  · intro i
    simp only [extended,join,Fin.append_right,Function.comp_apply]

end
end TargetReconstruction.ShortTest
