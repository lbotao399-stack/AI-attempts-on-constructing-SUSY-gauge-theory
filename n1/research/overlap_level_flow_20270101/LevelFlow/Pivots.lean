import LevelFlow.Leading

/-! Scale back each output to expose a matrix with identity diagonal. There is no bound on the other blocks in this argument. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

variable (T : Tests X V) (B : Family V X) {s : ℕ}
variable {ι : Type} [Fintype ι] {d : ℕ}
variable (h : T.works B s) (a : d ≤ s) {z : ℂ} (u : z ≠ 0)

def undo (h : T.works B s) (a : d ≤ s) (z : ℂ) (ι : Type) [Fintype ι] :
    Module.End ℂ (Rows V ι d) :=
  LinearMap.pi fun i => ((LinearEquiv.ofBijective _ (main_regular T B h (pos i)
      ((small i).trans a))).symm.toLinearMap).comp
    ((z ^ order (jet i))⁻¹ • (LinearMap.proj i))

include u in
theorem undo_inj : Injective (undo T B h a z ι) := by
  intro x y e
  funext i
  let m := LinearEquiv.ofBijective _ (main_regular T B h (pos i) ((small i).trans a))
  have q : m.symm ((z ^ order (jet i))⁻¹ • x i) = m.symm ((z ^ order (jet i))⁻¹ • y i) :=
    congrFun e i
  exact smul_right_injective _ (inv_ne_zero (pow_ne_zero _ u)) (m.symm.injective q)

include u in
theorem triangular : Unitri priority ((undo T B h a z ι).comp (step T B z ι d)) := by
  intro x i b
  let m := LinearEquiv.ofBijective _ (main_regular T B h (pos i) ((small i).trans a))
  change m.symm ((z ^ order (jet i))⁻¹ • step T B z ι d x i) = x i
  rw [at_field T B b,inv_smul_smul₀ (pow_ne_zero _ u)]
  exact m.symm_apply_apply _

end LevelFlow

#print axioms LevelFlow.undo_inj
#print axioms LevelFlow.triangular
