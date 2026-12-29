import XuGap.WardCoordinates
import XuGap.WardPolarity

/-!
# Operator norm matrix coordinates for the link calculation
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.Measured

variable {Ω : Type} [TopologicalSpace Ω] {T : LinkFlow Ω} {x : Ω}
    {I : Type} [Fintype I] [DecidableEq I] {A : Ω → Matrix I I ℂ}

theorem along_matrix (h : ∀ i j, Along T (fun w => A w i j) x) : Along T A x := by
  let L : (I → I → ℂ) →L[ℝ] Matrix I I ℂ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have p : Along T (fun w i j => A w i j) x :=
    along_pi fun i => along_pi fun j => h i j
  exact p.linear L

theorem Along.entry (h : Along T A x) (i j : I) :
    Along T (fun w => A w i j) x := by
  let L : Matrix I I ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun m => m i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact h.linear L.toContinuousLinearMap

theorem Along.scale (h : Along T A x) (c : ℂ) : Along T (fun w => c • A w) x := by
  apply along_matrix
  intro i j
  exact (along_const c).times (h.entry i j)

theorem Along.trace {B : Ω → Mat2} (h : Along T B x) :
    Along T (fun w => traceReal (B w)) x := by
  have l : Along T (fun w => ∑ i : Fin 2, B w i i) x :=
    along_sum _ (fun i w => B w i i) fun i => h.entry i i
  exact l.real

#print axioms XuGap.Measured.along_matrix
#print axioms XuGap.Measured.Along.entry
#print axioms XuGap.Measured.Along.scale
#print axioms XuGap.Measured.Along.trace

end XuGap.Measured
