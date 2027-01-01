import YM.CF.Operator.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory Unitary NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Real
attribute [local instance] YM.CF.opCStarAlgebra
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
theorem exp_diag_two (v : Fin 2→ℂ) :
    NormedSpace.exp (Matrix.diagonal v)=Matrix.diagonal (fun j=>Complex.exp (v j)) := by
  let D : (Fin 2→ℂ) →+* Mat2 := Matrix.diagonalRingHom (Fin 2) ℂ
  have hc : Continuous D := by
    change Continuous (Matrix.diagonal : (Fin 2→ℂ)→Mat2)
    apply continuous_matrix
    intro i j
    by_cases h:i=j
    · subst j; simpa [Matrix.diagonal_apply] using (continuous_apply i : Continuous fun v : Fin 2→ℂ=>v i)
    · simpa [Matrix.diagonal_apply,h] using (continuous_const : Continuous fun _ : Fin 2→ℂ=>(0:ℂ))
  have hmap := NormedSpace.map_exp D hc v
  change Matrix.diagonal (NormedSpace.exp v)=NormedSpace.exp (Matrix.diagonal v) at hmap
  rw [←hmap]
  congr 1
  funext j
  rw [Pi.coe_exp,←Complex.exp_eq_exp_ℂ]
end
end Step17Source.Occupied.HardTwo
