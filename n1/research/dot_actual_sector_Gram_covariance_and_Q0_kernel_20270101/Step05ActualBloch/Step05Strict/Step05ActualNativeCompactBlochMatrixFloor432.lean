import Step05ActualNativeCompactBlochFloor432
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite complex matrix version of the compact parameter floor.
The dimension is the fixed cell, never the number of coarse cells. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {P I J:Type}[TopologicalSpace P][CompactSpace P][Nonempty P]
  [Fintype I][Nonempty I][Fintype J]

theorem rawTopNativeCompactMatrixFloor432(C:P→Matrix J I ℂ)
    (hC:∀i j,Continuous (fun p=>C p i j))
    (hKer:∀p v,C p*ᵥv=0→v=0):
    ∃δ:ℝ,0<δ∧∀p v,δ*‖v‖≤‖C p*ᵥv‖:=by
  let A:=fun p=>(Matrix.mulVecLin (C p)).restrictScalars ℝ
  have hCont:Continuous (fun pv:P×(I→ℂ)=>A pv.1 pv.2):=by
    apply continuous_pi
    intro i
    change Continuous (fun pv:P×(I→ℂ)=>∑j:I,C pv.1 i j*pv.2 j)
    exact continuous_finset_sum _ (fun j _=>((hC i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd))
  have hUnit:∃v:I→ℂ,‖v‖=1:=by
    refine ⟨fun _=>1,?_⟩
    simpa using (pi_norm_const' (ι:=I) (1:ℂ))
  exact rawTopNativeCompactFamilyFloor432 A hCont hKer hUnit

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCompactMatrixFloor432
