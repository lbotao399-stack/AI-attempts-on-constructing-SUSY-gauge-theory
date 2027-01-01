import Paper.Tame
import TargetProductReadings.BareSlots

/-! Measurability and boundedness are stable under the full ordered Grassmann product. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {N : ℕ+} {c : SU2 → ℝ} {k : ℕ}

theorem tame_product {X : Type} [MeasurableSpace X]
    (f : Fin k → X → Grassmann N) (h : ∀ i, Tame (f i)) :
    Tame (fun U => (List.ofFn fun i => f i U).prod) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact tame_const _
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (h 0).mul (ih (fun i => f i.succ) (fun i => h i.succ))

theorem tame_scale {X W : Type} [MeasurableSpace X] [AddCommGroup W] [Module ℂ W]
    {f : X → W} (h : Tame f) (a : ℂ) : Tame (fun x => a • f x) :=
  Tame.smul measurable_const ⟨‖a‖,fun _ => le_rfl⟩ h

end
end TargetReconstruction.UniformOrder
