import TargetThinPolynomials.Slow

/-! On a finite-dimensional image it suffices to test any family that separates points. The estimate is independent for each test. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E] {a b : ℕ → E}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def slowForms (z : ℕ → ℝ) (hz : Tendsto z atTop atTop) (a : ℕ → V) :
    Submodule ℂ (Module.Dual ℂ V) where
  carrier := {g | slow z (fun n => g (a n))}
  add_mem' := fun h k => slow.add h k hz
  zero_mem' := slow.const hz (0:ℂ)
  smul_mem' := fun c _ h => (slow.const hz c).mul h

theorem all_forms [FiniteDimensional ℂ V] (hz : Tendsto z atTop atTop)
    (f : ℕ → V) (h : ∀ x : V, (∀ g : Module.Dual ℂ V,
      slow z (fun n => g (f n)) → g x = 0) → x = 0) (g : Module.Dual ℂ V) :
    slow z (fun n => g (f n)) := by
  let W := slowForms z hz f
  have e : W.dualCoannihilator = ⊥ := by
    apply W.dualCoannihilator.eq_bot_iff.mpr
    intro x hx
    exact h x ((W.mem_dualCoannihilator x).mp hx)
  have hW : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), e]
    simp
  change g ∈ W
  rw [hW]
  exact Submodule.mem_top

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.slowForms
#print axioms TargetThinPolynomials.all_forms
